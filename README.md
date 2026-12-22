# Erdős #64: the J29 length-nine exclusion

Nicolás Iglesias García ([ORCID 0009-0004-0815-436X](https://orcid.org/0009-0004-0815-436X))

**The result.** A finite simple graph on 29 vertices has three distinct ports `x`, `y` and `r` of degree two; all other vertices have degree at least three. It has no simple cycles of length 4, 8 or 16. The lengths of simple `x`–`y` paths lie in `{1} ∪ [5,9] ∪ [13,25]`; the lengths of simple `r`–`x` and `r`–`y` paths lie in `[5,8] ∪ [13,24]`. If `xy` is present and a shortest `x`–`y` path exists after removing that edge, the shortest length is not nine. Path lengths count edges, and intervals consist of integers. The degree, cycle and path-mask conditions refer to the original graph, before the deletion. No connectivity, biconnectivity or cubicity hypothesis is added.

This formalizes only the length-nine result with `xy` present in [the v0.7 article](https://doi.org/10.5281/zenodo.25546578), not the whole torso exclusion, its transfer to the specific order-69 subtype, or the Erdős–Gyárfás conjecture. The proof uses path and degree constraints and accounts for exterior contacts by whether the third port is a contact. It does not use a graph catalogue or an external search.

`Challenge.lean` is the self-contained statement with one deliberate proof hole. `Solution.lean` is the proof with no holes. Both import only Lean. For the exact comparison, use `comparator.json` and the pinned Lean 4.37.1 toolchain. With `lake` and `bubblewrap` available on Linux, run from a fresh checkout without a `.lake` directory:

```sh
lake comparator --paranoid
```

`lake build` builds just the solution. `lake build Challenge` builds the statement separately and reports its intentional hole. The theorem is `Erdos64.M9.shortest_withoutXY_ne_nine`, which uses only `propext`, `Classical.choice` and `Quot.sound`.
