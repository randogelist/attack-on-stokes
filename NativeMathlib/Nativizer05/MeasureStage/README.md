# Nativizer 05 — MeasureStage (N5-03)

Roots: Mathlib.MeasureTheory.Measure.MeasureSpace and Mathlib.MeasureTheory.OuterMeasure.Basic, exact revision db584cd6d46c92f209a44c0f1c829460d327499d.

This separate staging tree preserves original source files and inherits the upstream Apache 2.0 LICENSE at ../LICENSE. It is not a Lake package and is not placed inside the isolated N5-01 Mathlib library roots. Existing N5-01 source modules are referenced through ../closure.json when reached, rather than duplicated. The stage manifest records each copied file, its pinned imports, reused modules, and unresolved frontier. Do not mix canonical Mathlib module copies in one build environment.

The first extraction contains 10 new upstream modules. The recursive closure is open; no compiler or kernel check has been run.
