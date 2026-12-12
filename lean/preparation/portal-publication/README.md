# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős–Kac conjecture on the irrationality of the factorial divisor-sum series

## Original statement

    For every positive integer $k$, is the following real number irrational?
    
    $$\sum_{n=1}^{\infty}\frac{\sigma_k(n)}{n!}$$

## Source or original work

    Paul Erdős and Mark Kac, The American Mathematical Monthly 60 (1953), p. 47, Problem 4518. The positive-integer range is explicit in Erdős’s 1957 restatement, p. 213.

## Definitions and assumptions

    For positive integers $k$ and $n$, let $\sigma_k(n)=\sum_{d\mid n,\ d>0} d^k$ be the sum of the $k$th powers of the positive divisors of $n$.

## Source attribution

Authors: Paul Erdős, Mark Kac

Location: The American Mathematical Monthly 60 (1953), p. 47, Problem 4518, general conjecture. Erdős, On the irrationality of certain series (1957), p. 213, gives the explicit positive-integer range.

Erdős posed the exponent-one case in 1952, solved by J. B. Kelly in 1953. Robert Breusch’s 1954 solution covers exponent two. Schlage-Puchta and Friedlander, Luca, and Stoiciu independently proved exponent three. Kyle Pratt proved exponent four. Tokengrinder proved the full conjecture in Lean in 2026.

Previous manuscript commit: `0b65e7a2e9e5e1314387e8552d87fc2b0041d81e`

## 中文题名

埃尔德什–卡茨关于约数幂和阶乘级数无理性的猜想

## 中文题面

对每个正整数 $k$，下列级数的和都是无理数吗？

$$\sum_{n=1}^{\infty}\frac{\sigma_k(n)}{n!}$$

## 中文假设

对正整数 $k$ 和 $n$，记 $\sigma_k(n)=\sum_{d\mid n,\ d>0} d^k$，即 $n$ 的所有正约数的 $k$ 次幂之和。

## 中文来源说明

保罗·埃尔德什、马克·卡茨，《美国数学月刊》第 60 卷（1953 年），第 47 页第 4518 题。埃尔德什在 1957 年的论文第 213 页明确写出了正整数指数的范围。
