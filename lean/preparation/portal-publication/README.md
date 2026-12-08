# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Manna–Mandal–Tura Open Problem 14.6 on the ordinary distance quotient and integral spectrum of C-graphs

## Original statement

    Manna, Mandal and Tura ask in the last clause of Open Problem 14.6 to “develop the \(\mathcal C\)-graph theory of \(D\) through the quotient matrix, including integrality.” The ordinary distance matrix \(D\) has entries given by shortest-path lengths. The preceding clauses concern the distance signless Laplacian \(D^Q\).
    
    For a connected \(\mathcal C\)-graph \(G=C(\alpha_1,\ldots,\alpha_m)\) with creation blocks \(C_i\) of sizes \(\alpha_i\), determine the ordinary-distance quotient \(Q_D\) on the creation blocks, compute its characteristic polynomial and hence the full distance characteristic polynomial, and give an exact criterion on the sizes for all eigenvalues of \(D\) to be integers.
    
    For \(m\ge 2\), the Lean target specifies the following formulas. Put \(c_i=2\) if \(m-i\) is even and \(c_i=1\) otherwise, and put \(r_i=3-c_i\). The predicted row sum \(\sum_{v\in C_j}D_{uv}\) for any \(u\in C_i\) equals \((\alpha_i-1)c_i\) if \(i=j\), and \(\alpha_jr_{\max(i,j)}\) otherwise. In \(\mathbb Q[x]\), put
    $$
    b_i=(x+c_i)/\alpha_i-c_i,\qquad
    d_i=b_i+b_{i+1}+2r_{i+1},\quad s_i=-b_{i+1}-r_{i+1}\quad(i<m),\qquad d_m=b_m.
    $$
    With \(K_0=1,\ K_1=d_1,\ K_\ell=d_\ell K_{\ell-1}-s_{\ell-1}^{\,2}K_{\ell-2}\) for \(2\le\ell\le m\), set \(P=(\prod_i\alpha_i)K_m\). Show that
    $$
    \chi_{Q_D}(x)=P(x),\qquad
    \chi_D(x)=P(x)\prod_{i=1}^m(x+c_i)^{\alpha_i-1}.
    $$
    For \(B=2(\sum_i\alpha_i-1)\), show that the spectrum of \(D\) is integral exactly when \(P(x)\) divides \(\prod_{k=-B}^{B}(x-k)^m\) in \(\mathbb Q[x]\). In the connected one-block case, the distance characteristic polynomial is \(x\) and the spectrum is integral.

## Source or original work

    The last clause of Open Problem 14.6, p. 23. Open Problem 14.1, p. 22, also asks about distance integrality in the C-graph case. Definition 2.3 specifies the recursion. Section 6 and Lemma 2.7 give the general cograph distance identity and the twin-class spectral decomposition.

## Definitions and assumptions

    Use simple undirected graphs and a nonempty creation sequence of positive integers, with either parity of \(m\). Definition 2.3 starts with the edgeless graph on \(\alpha_1\) vertices. Each subsequent step takes the complement of the disjoint union of the previous graph and the complete graph \(K_{\alpha_i}\). The construction is connected for \(m\ge 2\). In the one-block case take the connected graph, which has one vertex.
