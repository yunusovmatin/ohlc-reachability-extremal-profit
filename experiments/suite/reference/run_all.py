"""Portable replay of unchanged checker algorithms. Standard library only.
Only output locations and archive-integrity scope are adapted. See README.md.
"""
from pathlib import Path
from contextlib import redirect_stdout
import hashlib,importlib.util,json,os,platform,shutil,sys,time

sys.dont_write_bytecode=True
BASE=Path(__file__).resolve().parent
FROZEN=BASE/'frozen'
WORK=BASE/'replay'
WORK.mkdir(exist_ok=True)


def frozen_hashes():
    return {p.relative_to(FROZEN).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(FROZEN.rglob('*')) if p.is_file()}


def load(name,relative):
    spec=importlib.util.spec_from_file_location(name,FROZEN/relative)
    mod=importlib.util.module_from_spec(spec)
    sys.modules[name]=mod
    spec.loader.exec_module(mod)
    return mod


def run_stage(name,mod,fields):
    folder=WORK/name
    folder.mkdir(exist_ok=True)
    mod.ROOT=folder
    if hasattr(mod,'HERE'): mod.HERE=folder
    if hasattr(mod,'hashes'): mod.hashes=frozen_hashes
    if hasattr(mod,'archive_hashes'): mod.archive_hashes=frozen_hashes
    with (folder/'stdout.txt').open('w',encoding='utf-8') as log,redirect_stdout(log):
        mod.main()
    got=json.loads((folder/'VERIFICATION.json').read_text(encoding='utf-8'))
    expected=json.loads((Path(mod.__file__).parent/'VERIFICATION.json').read_text(encoding='utf-8'))
    for field in fields:
        assert got[field]==expected[field],(name,field)
    print(name+': PASS; archived mathematical test fields reproduced')
    return got


def regressions(mod):
    records={}
    src=('A',1,2,0); bar=(1,1,-1,1)
    outputs=mod.local_outputs(src,bar,2,3,3)
    assert set(outputs)=={('W',1,None,-3)}
    for dst,cmd in outputs.items():
        assert mod.verify_certificate([cmd],[bar],2,3,3,source=src)==dst
    old_incomplete_guard=(2<2+3 and 1<3 and 1>1-3)
    corrected_guard=(1>=2 and max(2,1)<=1<=min(1,1+3-1))
    assert old_incomplete_guard and not corrected_guard
    actual=mod.oracle([(0,2,0,1),bar],2,3,3)[0]
    assert set(actual)=={('W',1,None,-3)}
    records['final_active_high_below_entry_rejected']=True
    cases=[
        ('absorb',('D',1,None,0),(2,3,0,1),2,2,3,('D',1,None,0)),
        ('wait_below',('W',0,None,0),(0,1,0,1),2,2,3,('W',0,None,0)),
        ('entry_no_stop',('W',0,None,0),(0,2,0,2),2,2,3,('A',1,2,0)),
        ('active_survival',('A',1,3,0),(2,4,2,3),2,3,3,('A',1,4,0)),
    ]
    for name,source,b,E,d,K,target in cases:
        image=mod.local_outputs(source,b,E,d,K)
        assert target in image
        assert mod.verify_certificate([image[target]],[b],E,d,K,source=source)==target
        records[name]=True
    image=mod.local_outputs(('A',1,2,0),(2,3,1,1),2,2,3)
    assert all(s[:2]!=('A',1) for s in image)
    records['touch_at_close_excludes_active_survivor']=True
    rejected=False
    try: mod.verify_certificate([[('C',1,1),('L',1)]],[(0,1,0,1)],1,1,1)
    except AssertionError: rejected=True
    assert rejected
    records['quota_exhausting_loss_block_rejected']=True
    (WORK/'CONSOLIDATION_REGRESSIONS.json').write_text(json.dumps(records,indent=2),encoding='utf-8')
    return records


def main():
    if not __debug__: raise RuntimeError('Run without -O; assertions are required.')
    started=time.perf_counter()
    expected=json.loads((BASE/'FROZEN_SHA256.json').read_text(encoding='utf-8'))
    assert frozen_hashes()==expected,'Frozen source/result integrity failure'
    legacy=load('phase7_legacy','arbitrary-candle-2026-11-02/verify_phase3.py')
    ref=WORK/'novelty-audit-2026-10-29'/'two-candle-test'/'validate.py'
    ref.parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(FROZEN/'novelty-audit-2026-10-29'/'two-candle-test'/'validate.py',ref)
    legacy.REF=ref
    baseline=run_stage('arbitrary-candle-2026-11-02',legacy,
                       ['counts','exhaustive_blocks','largest_observed','proposed_linear_lower_bound',
                        'quadratic_lower_bound','named_adversarial_sequences'])
    p6=load('phase7_p6','phase6-multi-entry-2026-11-02/verify.py')
    folder=WORK/'phase6-multi-entry-2026-11-02'; folder.mkdir(exist_ok=True)
    (folder/'K2_BASELINE.json').write_text(json.dumps(baseline),encoding='utf-8')
    relative={os.path.relpath(FROZEN/p,WORK):h for p,h in expected.items()}
    (folder/'INPUT_HASHES.json').write_text(json.dumps(relative),encoding='utf-8')
    r6=run_stage(folder.name,p6,['counts','maxima','exhaustive_blocks','seeded_stress',
                               'geometry_separation','fragmentation','counterexamples','named_cases','K2_reproduction'])
    p61=load('phase7_p61','phase6-1-hardness-2026-11-02/verify.py')
    r61=run_stage('phase6-1-hardness-2026-11-02',p61,
                 ['verdict','discrepancies','tests','examples','binary_large_K','coverage'])
    p62=load('phase7_p62','phase6-2-binary-k-2026-11-02/verify.py')
    r62=run_stage('phase6-2-binary-k-2026-11-02',p62,
                 ['verdict','discrepancies','tests','seed','named_cases','huge_quota',
                  'huge_price_range','malformed_quota_loop_rejected','coverage'])
    correction=regressions(p62)
    assert frozen_hashes()==expected
    result={'passed':True,'consolidation_date':'2026-11-03','python':platform.python_version(),
            'elapsed_seconds':round(time.perf_counter()-started,3),'frozen_files':len(expected),
            'frozen_integrity':True,'algorithms_modified':False,
            'adapters':'Output directories, legacy reference-file path, and integrity manifests/functions redirected to packaged frozen inputs; test configurations and algorithm bodies unchanged.',
            'legacy_counts':baseline['counts'],'phase6_counts':r6['counts'],
            'phase61_tests':r61['tests'],'phase62_tests':r62['tests'],
            'consolidation_regressions':correction,
            'runner_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'limits':'Finite computational replay, not external independent validation, human peer review or proof-assistant certification.'}
    (BASE/'RUN_RESULTS.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
    print('All stages and consolidation regressions passed.')


if __name__=='__main__': main()
