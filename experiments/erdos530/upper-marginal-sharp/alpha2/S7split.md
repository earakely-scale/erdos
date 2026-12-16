# Resuming S7 graph surveys by pattern

`s7_graphs.py survey --split S` saves each nonempty part of a chunk as soon as its C search finishes. Repeating the command resumes the missing parts. This is useful when a whole chunk takes longer than one run can last. The two 19-edge graphs used this partition in their threshold certificates. [19-edge computations](S7graphs11_m19.md)

## Partition of a chunk [proved]

Let `reps` be the orbit representatives of pairs $(I,e_1)$ for a graph with $m$ edges. Chunk $j$ of $k$ has list $P=\mathtt{reps}[j::k]$. For an integer $S\ge2$, give sub-run $i$ the list $P[i::S]$. Every position $r$ in $P$ has a unique remainder $i$ modulo $S$, so it occurs in exactly one sub-run. Each pattern specifies the first edge and includes all $(m-1)!$ orders of the remaining edges. Thus requests and certified tails add over the sub-runs. Empty slices contribute zero to both counts. [Pattern and edge-order certificate](S7graphs.md)

The largest split average $B$ on $P$ is the largest of the maxima on its nonempty slices. At threshold $T$, there is a tail with $B>T$ exactly when some slice has one. Each positive threshold run returns the exact maximum of its slice with an attaining order. Taking the largest such value gives a witness for the chunk. If every slice reports `above=0`, then $B\le T$ throughout the chunk. Starting a fresh incumbent on each slice can change the number of visited prefixes and which order first attains a tied maximum. The reported node and CPU totals sum the work of the selected runs. [Threshold certificate](S7threshold.md)

## Running and resuming

From this directory, the following commands compute chunk 1 of a two-chunk graph and then finish the graph with the same cache.

```sh
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o /tmp/s7-graphs
python3 -IB s7_graphs.py survey /tmp/s7-graphs --max-n 11 --min-n 11 \
    --graphs 'J???Wwkof_?' --threshold 2 --chunks 1 --split 3 --cache /tmp/s7-example.jsonl
python3 -IB s7_graphs.py survey /tmp/s7-graphs --max-n 11 --min-n 11 \
    --graphs 'J???Wwkof_?' --threshold 2 --split 3 --cache /tmp/s7-example.jsonl
```

An exact sub-run uses key `<graph6> j/k i/S`. Threshold mode appends ` T<scaled>`, where `scaled` is the threshold multiplied by $2^n$. When $S>|P|$, the stored indices are $0,\ldots,|P|-1$ and the key retains the requested $S$. A whole-chunk record takes precedence. Otherwise the driver uses a complete set of sub-runs with a common stride and threshold. If several strides are complete, it takes the smallest. All aggregate records are computed in memory.

Every invocation recognizes completed chunks, including a replay without `--split`. For an incomplete chunk, repeating the same `--split S` reuses its finished slices. Omitting `--split` requests the whole chunk. `--chunks` selects which chunk indices may start work. `--recheck` repeats the actual runs used for each selected exact row and compares every field apart from CPU time.

## Verification [computation]

The exact three-way runs reproduced the unsplit maxima and counts. The two-way runs found a witness one unit below each maximum and certified the bound at equality. [Verification log](logs/s7_split.log)

| Graph | Maximum $B$ | Patterns | Certified tails |
| --- | ---: | ---: | ---: |
| $C_5$ | $72/32$ | 6 | 144 |
| $C_7$ | $256/128$ | 20 | 14,400 |

The two 19-edge rows also replayed byte for byte from the 256 and 267 accepted sub-results, respectively. The replay translated the historical key spelling in a temporary cache. A single costly pattern can still require splitting its edge orders. The second graph's `0/19` sub-result uses the existing prefix mode's sum over 50 lines for that pattern. [19-edge certificate](S7graphs11_m19.md), [prefix mode](S7prefix.md)

Run the following block from this directory to reproduce the log. It writes the binary, caches and comparisons to a fresh temporary directory.

```sh
set -eu
work=$(mktemp -d)
before="$work/before"
mkdir -p "$before/alpha2" "$before/search"
base=28ef93146fb650bdbd07f3ce08e941b453b2df9d
src=experiments/erdos530/upper-marginal-sharp
git show "$base:$src/alpha2/s7_graphs.py" > "$before/alpha2/s7_graphs.py"
git show "$base:$src/search/graphs.py" > "$before/search/graphs.py"
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o "$work/s7-graphs"
binary="$work/s7-graphs"
missing="$work/no-such-binary"
old() { python3 -IB "$before/alpha2/s7_graphs.py" survey "$@"; }
run() { python3 -IB s7_graphs.py survey "$@"; }
compare() {
    diff -u "$1" "$2" > "$work/diff" || { cat "$work/diff"; return 1; }
    printf '%s, %s diff lines\n' "$3" "$(wc -l < "$work/diff")"
}
without_cpu() { awk '$1 ~ /^[0-9]+$/ && NF == 11 {$11="CPU"} {print}' "$1"; }

# Two historical threshold rows and one 17-edge exact row.
pair() {
    "$@" --max-n 11 --min-n 11 --graphs 'J??W?QQWrE?' 'J???Wwkof_?' \
        --threshold 2 --cache "$work/pair.jsonl"
}
pair old "$binary" > "$work/old-pair"
pair run "$missing" > "$work/new-pair"
compare "$work/old-pair" "$work/new-pair" "Previous driver vs replay, two threshold rows"
sed -n '1,/^rc=0$/p' logs/s7_threshold_cli.log > "$work/archive"
without_cpu "$work/archive" > "$work/a"
without_cpu "$work/new-pair" > "$work/b"
compare "$work/a" "$work/b" "Committed threshold transcript vs replay, CPU excluded"
cat logs/s7_graphs11.jsonl logs/s7_graphs11_m17a.jsonl > "$work/m17.jsonl"
m17() {
    "$@" --max-n 11 --min-n 11 --graphs 'JWDC?SIDWj?' --cache "$work/m17.jsonl"
}
m17 old "$missing" > "$work/old-m17"
m17 run "$missing" > "$work/new-m17"
compare "$work/old-m17" "$work/new-m17" "Previous driver vs replay, 17-edge exact row"
grep -F -A1 '11 JWDC?SIDWj? 17 ' logs/s7_graphs11_m17a.log > "$work/a"
grep -F -A1 '11 JWDC?SIDWj? 17 ' "$work/new-m17" > "$work/b"
compare "$work/a" "$work/b" "Committed exact row and witness vs replay"

# Exact maxima and decisions one unit below and at each maximum.
cycles() { run "$@" --graphs DLo 'F@Ue?'; }
cycles "$binary" --cache "$work/whole.jsonl" > "$work/whole"
cycles "$binary" --split 3 --jobs 2 --recheck 1 --cache "$work/parts.jsonl" > "$work/exact"
for g in DLo 'F@Ue?'; do
    case "$g" in
        DLo) low=71/32; high=9/4 ;;
        *)   low=255/128; high=2 ;;
    esac
    for t in "$low" "$high"; do
        run "$binary" --graphs "$g" --split 2 --threshold "$t" --cache "$work/parts.jsonl" > "$work/t"
        if [ "$t" = "$low" ]; then
            grep -F "a run found B = $high > $low" "$work/t" > /dev/null
        else
            grep -F "no run found a tail with B > $high" "$work/t" > /dev/null
        fi
        run "$missing" --graphs "$g" --threshold "$t" --cache "$work/parts.jsonl" > "$work/replay"
        compare "$work/t" "$work/replay" "$g threshold $t, replay without --split"
    done
done

# Resume one missing exact slice in the presence of other strides and thresholds.
run "$binary" --graphs DLo --split 2 --cache "$work/two.jsonl" > /dev/null
grep -Fv '"key": "DLo 0/1 1/3"' "$work/parts.jsonl" > "$work/resume.jsonl"
grep -F '"key": "DLo 0/1 1/2"' "$work/two.jsonl" >> "$work/resume.jsonl"
resume() { run "$@" --graphs DLo --cache "$work/resume.jsonl"; }
resume "$missing" --chunks 9 > "$work/incomplete"
grep -F '0/1 runs' "$work/incomplete" > /dev/null
lines=$(wc -l < "$work/resume.jsonl")
resume "$binary" --split 3 > "$work/resumed"
test "$(wc -l < "$work/resume.jsonl")" -eq "$((lines + 1))"
tail -1 "$work/resume.jsonl" | grep -F '"key": "DLo 0/1 1/3"' > /dev/null
resume "$missing" > "$work/replay"
compare "$work/resumed" "$work/replay" "Incomplete partitions, one missing exact slice recomputed"

# Mixed cache, one whole chunk and three slices of the other.
mixed() {
    run "$@" --max-n 11 --min-n 11 --graphs 'J???Wwkof_?' --cache "$work/mixed.jsonl"
}
mixed "$binary" --chunks 0 > "$work/partial"
grep -F '1/2 runs' "$work/partial" > /dev/null
mixed "$binary" --chunks 1 --split 3 > "$work/complete"
test "$(wc -l < "$work/mixed.jsonl")" -eq 4
mixed "$missing" > "$work/replay"
compare "$work/complete" "$work/replay" "Mixed cache, replay without --split or a binary"
test "$(wc -l < "$work/mixed.jsonl")" -eq 4
mixed "$missing" --max-m 14 > "$work/skipped"
grep -F 'cached_runs 2/2' "$work/skipped" > /dev/null

python3 -IB - "$work" <<'PY'
import json
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path.cwd()))
import s7_graphs as s7
from s7_threshold_test import decode, evaluate_order

work = Path(sys.argv[1])
def read(name):
    rows = [json.loads(line) for line in (work / name).read_text().splitlines()]
    data = {row["key"]: row["result"] for row in rows}
    assert len(data) == len(rows)
    return data

whole, parts = read("whole.jsonl"), read("parts.jsonl")
for g in ("DLo", "F@Ue?"):
    adj = decode(g)
    n, m = len(adj), len(s7.edges(adj))
    reps, _, _ = s7.pattern_orbits(adj)
    r = whole[f"{g} 0/1"]
    maximum, denom = int(r["scaled"]), int(r["denom"])
    for stride, t in ((3, None), (2, maximum - 1), (2, maximum)):
        suffix = "" if t is None else f" T{t}"
        runs = [parts[f"{g} 0/1 {i}/{stride}{suffix}"] for i in range(stride)]
        values = []
        for i, run in enumerate(runs):
            patterns = reps[i::stride]
            assert int(run["requests"]) == len(patterns)
            assert int(run["tails"]) == len(patterns) * math.factorial(m - 1)
            assert int(run["denom"]) == denom
            if t is not None:
                assert int(run["threshold"]) == t
                assert (run["above"] == "1") == ("scaled" in run)
            if "scaled" in run:
                value, mask, order, _ = s7.check_witness(adj, n, run)
                assert (mask, order[0]) in patterns
                v = int(run["scaled"])
                assert value * denom == v
                assert evaluate_order(work / "s7-graphs", adj, order, mask) << mask.bit_count() == v
                values.append(v)
        assert sum(int(row["requests"]) for row in runs) == int(r["requests"])
        assert sum(int(row["tails"]) for row in runs) == int(r["tails"])
        if t == maximum:
            assert not values
        else:
            assert max(values) == maximum
        mode = "exact" if t is None else f"T{t}"
        result = f"max {max(values)}/{denom}" if values else f"max <= {t}/{denom}"
        print(g, mode, result, "requests", r["requests"], "tails", r["tails"],
              "verified witnesses", len(values))

g = "J???Wwkof_?"
mixed = read("mixed.jsonl")
assert set(mixed) == {f"{g} 0/2"} | {f"{g} 1/2 {i}/3" for i in range(3)}
print("Mixed cache, 1 whole chunk + 3 sub-runs, 4 lines before and after replay, 2/2 exact chunks")

# Use only the accepted sub-result values, dropping aggregate and prefix rows.
with (work / "m19-parts.jsonl").open("w") as out:
    for line in Path("logs/s7_graphs11_m19.jsonl").read_text().splitlines():
        row = json.loads(line)
        fields = row["key"].split()
        if len(fields) == 5 and fields[3] == "sub":
            graph, chunk, threshold, _, piece = fields
            row["key"] = f"{graph} {chunk} {piece} {threshold}"
            print(json.dumps(row), file=out)
PY
m19() {
    run "$missing" --max-n 11 --min-n 11 --threshold 2 \
        --graphs 'Jk???{]J`[?' 'JW??ww[O{w?' --cache "$1"
}
cp logs/s7_graphs11_m19.jsonl "$work/m19-original.jsonl"
test "$(wc -l < "$work/m19-parts.jsonl")" -eq 523
m19 "$work/m19-original.jsonl" > "$work/m19-reference"
m19 "$work/m19-parts.jsonl" > "$work/m19-replay"
compare "$work/m19-reference" "$work/m19-replay" "19-edge rows from 523 accepted sub-results"
echo rc=0
```
