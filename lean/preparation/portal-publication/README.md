# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Claesson–Dukes–Kubitzke image of improper partition matrices (Chern–Fu, Question 5.5)

## Original statement

    For every $n\ge 1$ and every inversion sequence $e=(e_1,\dots,e_n)$ with $0\le e_j\le j-1$ for $1\le j\le n$, define the set of values appearing in the whole sequence and its largest value below a given index, with zero included by default.
    $$
    A(e)=\{e_j:1\le j\le n\},\qquad
    b_e(i)=\max\bigl(\{0\}\cup\{a\in A(e):a<i\}\bigr).
    $$
    
    Show that $e\in\Pi_n(\operatorname{IPPM}_n)$ if and only if every integer $1\le i<n$ satisfies the following implication.
    $$
    \bigl(i\notin A(e)\ \land\ (i-b_e(i))\bmod 2=1\bigr)
    \ \Longrightarrow\ e_i=e_{i+1}.
    $$

## Source or original work

    Shane Chern and Shishuo Fu, Signed counting of partition matrices, arXiv:2508.21318v2, 23 April 2026. DOI 10.48550/arXiv.2508.21318. §5, Question 5.5, p. 26.

## Definitions and assumptions

    Let $n\ge 1$ and $[n]=\{1,\dots,n\}$. A partition matrix on $[n]$ is an upper triangular $k\times k$ matrix of subsets of $[n]$ whose nonempty cells partition $[n]$. Every row and column contains a nonempty cell. Write $\operatorname{row}_P(t)$ and $\operatorname{col}_P(t)$ for the row and column of the unique cell containing $t$. If $a<b$, then $\operatorname{col}_P(a)\le\operatorname{col}_P(b)$.
    
    An adjacent pair $(i,i+1)$ is an ascent or a descent when it lies in a single column and its row indices strictly increase or strictly decrease, respectively. Such a pair is proper when $i$ has the same parity as the least label in that column. Write $\operatorname{IPPM}_n$ for the partition matrices on $[n]$ with no proper ascents or descents, of any permitted dimension $k$.
    
    The fixed Claesson–Dukes–Kubitzke map sends $P$ to the sequence with entries
    $$
    \Pi_n(P)_j=\sum_{d=1}^{\operatorname{row}_P(j)-1}n_d,\qquad
    n_d=\sum_{r=1}^k |P_{r,d}|.
    $$
    The sum is zero for labels in the first row.
