# MOBTERM_LK48. A 21-count reduction for cap five and two excluded regions

Erdős #530, P9bq (t-75272f94f2), **outcome (c)**.
[Checker](mobterm_lk48.py) · [Integer prices](mobterm_lk48_prices.txt) · [Log](mobterm_lk48.log)

**[paper proof] [exact computation]** Cap five is feasible if and only if the
two-stage problem in §2 is feasible. Its first stage specifies 21 counts and
the neighbours added at 596 fixed sites. The second is a binary linear
problem on 53,539 edges in disjoint classes. It has no four-set variables.
The first stage still has many choices.

**[paper proof] [exact computation]** No solution has all 21 counts within
6 of [LK47](MOBTERM_LK47.md)'s S181 counts, or all within 2 of its S200
counts. This excludes even complete rearrangements of the edges in those
ranges. **[open]** Outside these boxes we still do not know whether the
minimum possible maximum degree is 5 or 6. The bounds for #530 are unchanged.

## 1. A necessary condition on 21 integers

**[exact computation]** We use [LK15](MOBTERM_LK15.md)'s fixed $k=11$
Möbius core $X$, its graph $G$ and threshold $T_4=1600$. There are 2,473
sites and 2,583 edges. We seek extra edges $S$ disjoint from $G$ with
$\deg_S(x)\le b_x=5-\deg_G(x)$. Thus $|S|\le\lfloor7199/2\rfloor=3599$.
The load of a pair $p$ in a graph is the number of four-element subsets
containing $p$ that split into two pairs of equal sum and have no graph edge.
By monotonicity we need only check [LK19](MOBTERM_LK19.md)'s 4,639 rows
$p$ with $e_p=\operatorname{load}_G(p)-1599>0$. Their lengths form a
set $D$ of size 21. Write $h_d$ for the number of edges of **all** of
$S$ of length $d\in D$.

**[paper proof]** For $p=\{a,b\}$ with $a<b$, put $s=a+b$, $d=b-a$.
The possible opposite pairs completing $p$ to an additive four-set have
sum $s$ or length $d$. For a third site $x$, the three pairings give
possible partners
$s-x,\ x-d,\ x+d$. Among pairs with distinct ends the only one with
both labels is $p$ itself. In a graph $H$, if $p$ is absent, its load
therefore counts the nonedges of these two classes avoiding
$B_H(p)=\{a,b\}\cup N_H(a)\cup N_H(b)$. If $p$ is present the load is zero.

For a row $p\notin S$, an edge of $S$ touching $a$ or $b$ kills at most
three completions, by the three possible partners. Every other edge of
$S$ kills at most one, and then it has one of the two labels. Write $u_s$
for the number of edges of $S$ of sum $s$. This proves
$$
                 g_p:=e_p-3(b_a+b_b)\ \le\ h_d+u_s.                 \tag{1}
$$
The nonedges used in the load count for (1) are nonedges of $G$. Edges
outside any proposed smaller core still count in (1).

Fix $d$. Sort its rows by decreasing $g_p$, obtaining $g_1,\dots,g_m$.
If $h_d=j$, at most $j$ of those rows are in $S$. The remaining rows of
length $d$ have distinct sums. For each such sum the only pair of length
$d$ is the absent row itself. Thus the sets counted by their $u_s$ are
disjoint and contain no length-$d$ edge. Dropping the $j$ largest
requirements gives
$$
                   \sum_{i>j}(g_i-j)_+\ \le\ 3599-j.               \tag{2}
$$
Take $m_d$ to be the first $j\ge0$ passing (2). Testing through $m$
suffices here since each group has at most 1,776 rows. Every solution
has $h_d\ge m_d$.

**[paper proof]** There is a complementary sufficient test for a row.
Let $k_p$ count the length-$d$ nonedges of $G$ other than $p$ meeting
$B_G(p)$. If $p\notin S$, at least $h_d-k_p$ of the new length-$d$ edges
are distinct opposite pairs in the original load. Hence
$$
                  h_d\ \ge\ e_p+k_p                              \tag{3}
$$
discharges $p$ regardless of the other choices. This holds also for
$p\in S$, whose load vanishes.

## 2. The equivalent finite problem

**[exact computation]** Applying (3) at the floors $m_d$ discharges
2,330 rows. Let $R$ consist of the 2,309 remaining rows, $A$ their 973
sums, and $W_0$ their 595 endpoints. Among nonedges of $G$ outside
$W_0$ only $\{-16147,-14410\}$ has both a length in $D$ and a sum in
$A$. Put $W=W_0\cup\{-16147\}$. On $X\setminus W$ keep exactly the
nonedges of $G$ in the table below.

| Class index | Number of classes | Edges |
|---|---:|---:|
| Length $d\in D$ | 21 | 14,075 |
| Sum $s\in A$ | 973 | 39,464 |

These classes are disjoint. The checker constructs them on the full
complement of $W$, without requiring membership in LK15's pool.

**[paper proof]** The problem is the existence of the following choices.

1. Choose integers $m_d\le h_d\le3599$ with $\sum h_d\le3599$. Choose the
   set $J$ of added edges meeting $W$. These are any nonedges of $G$
   meeting $W$, including edges to arbitrary outside sites. Require
   $\deg_J(x)\le b_x$ everywhere. One encoding lists at each $w\in W$
   at most $b_w$ neighbours in $X\setminus(\{w\}\cup N_G(w))$, without
   duplicates and with mutual listings inside $W$. This takes at most
   1,660 neighbour slots in total.
2. Select a subset $Y$ of the table edges. Use a binary variable per
   edge. Require $\deg_Y(x)\le b_x-\deg_J(x)$ and, writing $n_d,n_s'$
   for the numbers selected in the respective classes,
   $n_d=h_d-|\{p\in J:\operatorname{length}(p)=d\}|$.
   Set $H=G\cup J$. For each $p\in R\setminus J$ still failing (3),
   form $C_p$ of table edges of length $d$ or sum $s$ meeting
   $N_H(a)\cup N_H(b)$. Impose
   $$
      n_d+n_s'-\sum_{q\in C_p}1_{q\in Y}\ \ge\
                              \operatorname{load}_H(p)-1599.       \tag{4}
   $$
   There are at most 30 correction terms in (4), since each of at most
   ten neighbours has at most three partners. With the class totals as
   variables, only those corrections and two totals enter a row.

To see necessity, take an actual solution and split off $J$. Outside
$W$ drop every edge absent from the table. This preserves all 21 counts.
It cannot affect a retained row, since both endpoints of the row lie
in $W$ and any outside edge killing a completion must be its opposite
pair. The other rows are still discharged by the floors. For each row
in (4) exactly the selected opposite pairs avoiding the two neighbourhoods
kill completions still live in $H$. None touches the row itself, and for
a fixed row distinct opposite pairs kill distinct completions. This gives
the left side of (4) exactly. Conversely $S=J\cup Y$ has the required
degree cap and counts. The same equality proves the load bound for (4),
and membership in $J$, (3), or monotonicity handles every other pair.

**[exact computation]** The checker also projects both archived states.
For every retained row it compares the reduced load with a fresh count
from the original 6,226,269 four-sets. It checks the lifted graph on
all 4,639 rows. Here “active” means a retained row still failing (3).

| State | $\#J$ | $\#Y$ | Dropped | Active | Active outside $J$ | Correction terms in (4), total | Loaded | Excess | Maximum |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| S181 | 915 | 2,493 | 66 | 278 | 214 | 63 | 41 | 181 | 1,638 |
| S200 | 919 | 2,490 | 77 | 269 | 209 | 39 | 47 | 200 | 1,614 |

In particular the projected S200 passes at threshold 1,615. Neither
passes at 1,600. The checker evaluates $\operatorname{load}_H$ using
the two nonedge histograms from §1, subtracting one for the double count
of $p$ and then subtracting the distinct nonedges meeting $B_H(p)$.

## 3. Excluding boxes of counts before choosing neighbours

**[paper proof]** This test uses only (1) and the degree budgets. Work
on all of $X$. Fix a box $l_d\le h_d\le r_d$ and a set $T$ of sums.
Form the graph $P$ of all nonedges of $G$ with length in $D$ **or** sum
in $T$. Let $y_s$ count selected edges of sum $s$ with length outside $D$.
Counting edges just once and bounding the degrees component by component gives
$$
  \sum_{d\in D} h_d + \sum_{s\in T} y_s
   = |S\cap P|
   \le B:=\sum_{K\text{ component of }P}
      \left\lfloor \frac12\sum_{v\in K}\min(b_v,\deg_P(v))\right\rfloor .       \tag{5}
$$

For $s\in T$, let $F_s$ be the edges in $P$ with sum $s$ **and** length
in $D$. All rows of sum $s$ lie in $F_s$. Enumerate each possible
$Q\subseteq F_s$ for $S\cap F_s$. If $p$ is a row in $F_s\setminus Q$,
write $d_p$ for its length and $c_p=g_p-|Q|$. Equation (1) gives
$y_s+h_{d_p}\ge c_p$, since $u_s=y_s+|Q|$. Put
$$
          Z=\max\big(\{0\}\cup\{c_p-r_{d_p}:p\text{ such a row}\}\big).
$$
In particular $y_s\ge Z$.

Use nonnegative prices $\alpha_v$ for sites, $\beta_d$ for lengths,
and $\gamma_p$ for rows with sums in $T$, zero elsewhere. Require
$$
     \sum_{p:\,\mathrm{sum}(p)=s}\gamma_p\le1,\qquad
     \beta_d+\sum_{p:\,d_p=d}\gamma_p\le1 .
$$
For each $s$ compute the minimum $M_s$ over the subsets $Q$ of
$$
     Z+\sum_{p\text{ row in }F_s\setminus Q}
         \gamma_p(c_p-l_{d_p}-Z)_+
       +\sum_{\{a,b\}\in Q}(\alpha_a+\alpha_b+\beta_{|b-a|}).       \tag{6}
$$
Here and below all prices in the file are divided by 1,000.

To verify the certificate, use the actual $Q=S\cap F_s$. Each positive
part in (6) is at most $(y_s-Z)+(h_{d_p}-l_{d_p})$, both terms being
nonnegative. By the first price constraint, $Z$ and the terms involving
$y_s-Z$ together cost at most $y_s$. Summing over $s$, all endpoint
charges cost at most $\sum_v b_v\alpha_v$ because the $Q$'s are disjoint.
For each $d$, the length charges and the remaining row terms together cost
at most $\beta_d h_d+(1-\beta_d)(h_d-l_d)$. Since the minima can
only decrease this total, (5) implies the necessary inequality
$$
       \sum_{s\in T} M_s+\sum_{d\in D}(1-\beta_d)l_d
                      -\sum_v b_v\alpha_v \ \le\ B.               \tag{7}
$$

**[exact computation]** For a centre $h^0$ from LK47 and radius $r$ take
$l_d=\max(0,h^0_d-r)$ and $r_d=h^0_d+r$. Choose $T$ to consist of the sums
of all rows with $g_p>h^0_{d_p}$. Each $F_s$ has at most ten edges. The
checker reads only the prices and the accepted states as certificate data.
It recomputes all minima and both sides of (7) in integer thousandths.

| Centre | Radius | Sums | Subsets checked | $\sum M_s$ | Left of (7) | $B$ |
|---|---:|---:|---:|---:|---:|---:|
| S181 | 6 | 48 | 14,904 | 506.324 | 3,403.072 | 3,398 |
| S200 | 2 | 41 | 17,940 | 355.984 | 3,401.484 | 3,399 |

Both violate (7). A search for a valid graph can discard these boxes
before it chooses $J$. The radii measure changes in the 21 counts. They
place no upper limit on the number of edge swaps.

**[evidence]** To find prices, a development LP maximised the left side
of (7) subject to the price constraints and a bound on $M_s$ from each
subset in (6). We rounded site prices to the nearest thousandth and the
other prices down to thousandths. Verification uses only integer arithmetic.

## Reproduction

**[exact computation]** From this directory with the Python dependencies
of LK19, run

~~~sh
python3 -IB mobterm_lk48.py | cmp - mobterm_lk48.log
~~~

The timed replay took 74.04 s wall time and peaked at 2,892,236 KiB RSS
(GNU time, Linux). The timing goes to stderr. Assertions are mandatory.
The pool rebuild and both LK47 comparisons are included in this measurement.

**[open]** The reduction concerns arbitrary added edges on the fixed core.
Reachability by the refinement rules is a separate question. For context
on Sidon containers, see Shubham Milind Phal and Gemini, *An Upper Bound
Below $\sqrt N$ for Guaranteed Sidon Subsets of $N$-Element Sets*, section
“Sub-Exponential Degree-One Containers for Near-Extremal Sidon Sets”.
The finite instance and test threshold here come from LK15 and LK19.
