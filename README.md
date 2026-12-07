This repository contains Lean code for a counterexample to the smooth four-dimensional Poincaré conjecture.

We recommend starting with the [outline of the argument](./outline.pdf). The [full write-up](./exotic4sphere.pdf) 
is also available. Both documents were produced using Claude.

Levent Alpoge produced the Lean code at Anthropic using an internal version of Claude. John Baldwin shared the code 
with us (a group of topologists), and we are posting it with Levent’s permission.

Like OpenAI’s monopole argument, this approach uses monopoles, but the construction of the exotic 4-sphere is different. 
Also, the gauge group here is $SU(2) \times SU(2) \times U(1) \times U(1)$, while the OpenAI argument uses $SU(2)^4$. 
The argument here makes no direct reference to the Yamabe invariant.

We hope to eventually write a more accessible account. In the meantime, we are sharing the code and both documents 
so that others can examine the argument.
