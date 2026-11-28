"""Check the worked OHLC example using the inherited direct tick oracle."""
from pathlib import Path
import sys
import unittest

root = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/"experiments/suite/phase8-extremal-profit-2026-11-03"))
from extrema import Bar, optimise
from verify import oracle, replay


class WorkedExample(unittest.TestCase):
    def test_full_tick_support_and_extrema(self):
        bars=[Bar(2,5,0,2)]
        states, _, _=oracle(bars,3,3,1)
        self.assertEqual({cash for mode,j,_,cash in states if mode=="D" and j==1}, {-3,-2,-1})
        _, result=optimise(bars,3,3,1)
        self.assertEqual((result["DK_min"][0],result["DK_max"][0]),(-3,-1))

    def test_two_admissible_waypoint_sequences(self):
        bars=[Bar(2,5,0,2)]
        self.assertEqual(replay([[2,3,0,5,2]],bars,3,3,1),("D",1,None,-3))
        self.assertEqual(replay([[2,5,2,0,2]],bars,3,3,1),("D",1,None,-1))


if __name__=="__main__":
    unittest.main()
