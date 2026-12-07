"""Generate independent three-colour conflict trees for the six edge orbits."""

import argparse
from pathlib import Path
import re

from check import cayley_graph


def generate(graph, partner):
    rows = list(graph)
    rows[0] = tuple(w for w in graph[0] if w != partner)
    rows[partner] = tuple(w for w in graph[partner] if w != 0)
    # These anchor colours are fixed by the published finite-check statements.
    colors = {0: 0, (2 if partner == 1 else 1): 1}
    branches = 0

    def tree():
        nonlocal branches
        if len(colors) == len(rows):
            raise ValueError("Found a 3-coloring of an edge deletion")
        chosen = None
        conflicts = {}
        for v in range(len(rows)):
            if v in colors:
                continue
            blockers = {colors[w]: w for w in rows[v] if w in colors}
            if chosen is None or len(blockers) > len(conflicts):
                chosen, conflicts = v, blockers
        branches += 1
        children = []
        for color in range(3):
            if color in conflicts:
                children.append(f"(.conflict {chosen} {conflicts[color]})")
            else:
                colors[chosen] = color
                children.append(tree())
                del colors[chosen]
        return f"(.branch {chosen} {' '.join(children)})"

    term = tree()
    return term, branches


def use_formal_conjectures(text):
    # The standalone file supplies its own five graph predicates and ends with
    # a True ↔ existence wrapper. Keep its witness proof between those parts.
    start = text.index("namespace SimpleGraph\n")
    witness = text.index("inductive ColorCert where", start)
    wrapper = text.index("/- In this standalone file", witness)
    preamble = text[:start].replace("import Mathlib", "import FormalConjectures.ErdosProblems.«944»")
    target = """
theorem pinnedFC_checked : type_of% @_root_.Erdos944.erdos_944.variants.dirac_conjecture.k_eq_four.{u} :=
  k_eq_four_witness

#print axioms pinnedFC_checked

end Erdos944
"""
    return preamble + text[witness:wrapper] + target


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Kitamura's pinned standalone Lean file")
    parser.add_argument("output", type=Path, help="path for the file with fresh proof trees")
    parser.add_argument("--formal-conjectures", action="store_true",
                        help="use FC's graph predicates and exact k_eq_four target")
    args = parser.parse_args()
    if args.output.resolve() == args.source.resolve():
        parser.error("choose an output path distinct from the published source")
    text = args.source.read_text()
    graph = cayley_graph()
    for partner in graph[0]:
        term, branches = generate(graph, partner)
        # At this revision each of the six certificate bodies occupies one line.
        decl = rf"^(def cert_{partner} : ColorCert :=\n)[^\n]+"
        text, matches = re.subn(decl, lambda m: m[1] + "  " + term, text, flags=re.M)
        if matches != 1:
            raise ValueError(f"Expected one declaration for cert_{partner}; found {matches}")
        print(f"edge (0,{partner}): {branches} ternary branches, {2 * branches + 1} leaves")
    if args.formal_conjectures:
        text = use_formal_conjectures(text)
    args.output.write_text(text)


if __name__ == "__main__":
    main()
