from itertools import combinations
from pathlib import Path

def main():
    blocks = [tuple(map(int, line.split())) for line in Path(__file__).with_name("C_94_6_2_302.txt").read_text().splitlines() if line.strip()]
    if len(blocks) != 302 or any(len(b) != 6 or len(set(b)) != 6 or not all(1 <= x <= 94 for x in b) for b in blocks):
        raise ValueError("Invalid block count, size or point")
    if len(set(map(frozenset, blocks))) != 302:
        raise ValueError("Duplicate blocks")
    expected = set(combinations(range(1, 95), 2))
    covered = {p for b in blocks for p in combinations(sorted(b), 2)}
    missing = expected - covered
    print(f"Blocks: {len(blocks)}; covered: {len(covered)}/{len(expected)}; missing: {len(missing)}")
    if missing:
        raise ValueError(f"Missing pairs: {sorted(missing)}")

if __name__ == "__main__":
    main()
