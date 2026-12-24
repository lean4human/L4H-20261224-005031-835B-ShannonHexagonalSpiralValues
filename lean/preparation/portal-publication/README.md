# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The first twenty thousand labels of a hexagonal spiral

## Original statement

    Use coordinates $(x,y)$ for hexagons, with the positive axes pointing east and northeast. The six neighbor steps in counterclockwise order are
    $$(0,1),\ (-1,1),\ (-1,0),\ (0,-1),\ (1,-1),\ (1,0).$$
    Start at $(0,0)$ with $a(1)=2$. For each $r=1,2,\ldots$, first visit $(r,1-r)$. From there take $r-1$ steps in the first direction above and $r$ steps in each of the remaining five directions in order. This lists the $6r$ cells of ring $r$.
    
    At each new cell write the least unused positive integer having greatest common divisor greater than $1$ with **each** already filled neighbor. The common factors may differ. Let $a(n)$ be the label at the $n$th visit, counting the center.
    
    For $1\le n\le 20000$, verify that $a(n)$ equals row $n$ of Scott R. Shannon’s table for A396357. All twenty thousand labels are included in the target. The first sixty eight, read across rows, are
    
    $(2,4,6,8,10,12,14,16,18,20)$  
    $(15,24,22,26,28,30,3,21,36,32)$  
    $(34,38,40,5,25,45,33,11,44,42)$  
    $(7,35,60,9,27,39,48,46,50,52)$  
    $(54,56,70,55,65,75,51,66,77,88)$  
    $(58,84,49,63,90,57,69,72,78,81)$  
    $(96,62,64,68,74,76,80,82)$
    
    The earlier neighbors of the eleventh cell are exactly cells $3$ and $10$, with labels $6$ and $20$. The least possible label is $a(11)=15$.

## Source or original work

    Scott R. Shannon supplied the table, diagrams and example. The coordinate rule follows Alienchisel’s axial description in Open Math Agents with the six neighbor differences listed explicitly.

## Definitions and assumptions

    The center is row $1$ of the table. For example, $15$ shares the factor $3$ with $6$ and the factor $5$ with $20$.
