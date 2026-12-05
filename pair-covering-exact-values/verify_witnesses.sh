#!/usr/bin/env bash
# Verify every upper-bound design: pairs covered, block sizes, block count.
set -e
cd "$(dirname "$0")"
V=tool/verify_cover.py
python3 $V c36_10_2/witness18_doubled.txt 36 10 18
python3 $V c46_13_2/witness17.txt 46 13 17
python3 $V c52_14_2/witness19.txt 52 14 19
python3 $V c56_15_2/witness19_from_57_15.txt 56 15 19
python3 $V c62_17_2/witness18_sa_seed2.txt 62 17 18
python3 $V c65_14_2/witness28_canli.txt 65 14 28
python3 $V c66_18_2/witness18_doubled.txt 66 18 18
python3 $V c67_18_2/witness19_ljcr121.txt 67 18 19
python3 $V c67_18_2/witness19_constructed.txt 67 18 19
python3 $V c69_19_2/witness18_perona.txt 69 19 18
python3 $V c70_15_2/witness28_ljcr121.txt 70 15 28
python3 $V c73_13_2/witness39_ljcr121.txt 73 13 39
python3 $V c73_17_2/witness23_atzeni.txt 73 17 23
python3 $V c80_22_2/witness18_ljcr.txt 80 22 18
python3 $V c81_21_2/witness20_tripled.txt 81 21 20
# supplementary candidates (not among the thirteen): LJCR 1.2.1 designs
python3 $V supplementary/witness19_c48_13_ljcr121.txt 48 13 19
python3 $V supplementary/witness18_c58_16_ljcr121.txt 58 16 18
python3 $V supplementary/witness18_c76_21_ljcr121.txt 76 21 18
echo "all witnesses OK"
