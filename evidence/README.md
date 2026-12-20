# Verification record

These files contain the density-related entries from a larger, completed Lean replay. They preserve the source digests, the list of modules replayed and the axiom reports. They document a previous build. For a fresh compilation and kernel replay, use the [rebuild instructions](../README.md#rebuild-the-lean-proofs).

* [lean.sha256](lean.sha256) identifies the 161 extension modules by SHA-256. Paths are relative to [lean/](../lean/).
* [kernel.txt](kernel.txt) lists the 161 modules from the successful replay stages. No compiled Lean objects are distributed here.
* [axioms.txt](axioms.txt) contains the reports for 1,057 named extension declarations, including 805 theorems and lemmas, plus the upstream ball theorem. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`.
* [graphs.txt](graphs.txt) records four local configurations. Each printed list uses zero at the root by convention. The actual height at the root is unconstrained. The checks cover all 276 nonempty subsets of the four sets of nonroot vertices, counting each configuration separately.
* [figures.sha256](figures.sha256) identifies the two generated TeX figure blocks in the submitted source, from each opening `\begin{figure}` through its closing `\end{figure}`, with LF line endings and no trailing newline. The values come from the formulas in Proposition 1 and the edge-disjoint paths in Section 6.

The extension proof files match the recorded bytes. The verifier retains the original declaration checks and compilation order restricted to the density dependencies. It omits incremental reuse of compiled extension files. The audit covers the named declarations selected by the verifier. Imported libraries are checked through their pinned versions and the upstream theorem’s axiom report.
