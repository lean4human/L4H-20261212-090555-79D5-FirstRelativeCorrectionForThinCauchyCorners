# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    First relative correction for thin Cauchy corners

## Original statement

    Determine the first relative correction to $\sqrt{r\arctan s}$ in the full trace norm. Prove the expansion
    $$\frac{\|C_{a,L,R}\|_1}{\sqrt{r\arctan s}}
     =1+\frac r2\left(\frac{\operatorname{Re}Z}{B}+\frac1{\sqrt3}
     \sqrt{\frac DB-\frac{|Z|^2}{B^2}}\right)+O(r^2),$$
    with an absolute remainder constant, uniformly over $s\ge r$ including $s=\infty$.

## Source or original work

    loning, Trureturing Books, issue 10057, 2026. Second checklist item, verify the first correction.

## Definitions and assumptions

    Let $a>0$ and $L,R\in[0,\infty]$ with $m=\min(L,R)<\infty$ and $M=\max(L,R)$. Use complex Lebesgue $L^2$ spaces on the open intervals, with $L^2(0,0)=\{0\}$. Let $C_{a,L,R}\colon L^2(0,R)\to L^2(0,L)$ be the integral operator with kernel $[a-i(u+v)]^{-1}$. Write $\|\cdot\|_1$ for the full trace norm. The kernel may be extended by zero to the full real line. Put $r=m/a$ and $s=M/a$. Assume $0<r\le 1/2$ and use $\arctan(\infty)=\pi/2$. In units with $a=1$, set $q(v)=(1-iv)^{-1}$, $p(v)=iq(v)^2$,
    $$B=\arctan s=\int_0^s|q(v)|^2\,dv,\quad D=\int_0^s|p(v)|^2\,dv,\quad Z=\int_0^s\overline{q(v)}p(v)\,dv.$$

## Source attribution

Authors: loning

Location: Second checklist item, verify the first correction. 核对清单第二项，核验首个相对修正。

loning supplied the subsequent written proof in the same issue thread. The first relative correction in Theorem and the two-row Gram calculation and remainder estimate in Thin-side expansion. loning 在同一议题的后续评论中给出了书面证明。定理中的首个相对修正公式，以及薄边展开一节的两行格拉姆矩阵计算与余项估计。

Previous manuscript commit: `45bb38dc225c1007dbcf02b8f859861d2d78a158`

## 中文题面

求完整迹范数相对主项 $\sqrt{r\arctan s}$ 的首个修正。证明展开式
$$\frac{\|C_{a,L,R}\|_1}{\sqrt{r\arctan s}}
 =1+\frac r2\left(\frac{\operatorname{Re}Z}{B}+\frac1{\sqrt3}
 \sqrt{\frac DB-\frac{|Z|^2}{B^2}}\right)+O(r^2),$$
其中余项常数绝对且对 $s\ge r$ 一致，包括 $s=\infty$。
