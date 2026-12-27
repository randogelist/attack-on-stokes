import EmporerAllDimensions.Spine.TorusAtlas.LaneExchange
import EmporerAllDimensions.Spine.TorusAtlas.SquareShells
import EmporerAllDimensions.Spine.TorusAtlas.RowShift
import EmporerAllDimensions.Spine.TorusAtlas.RadialDecay
import EmporerAllDimensions.Spine.TorusAtlas.SpectralWeight
import EmporerAllDimensions.Spine.TorusAtlas.CellShift
import EmporerAllDimensions.Spine.TorusAtlas.SincPacket
import EmporerAllDimensions.Spine.TorusAtlas.ResidualMatrix
import EmporerAllDimensions.Spine.TorusAtlas.AliasedTrace
import EmporerAllDimensions.Spine.TorusAtlas.SkewDerivative
import EmporerAllDimensions.Spine.TorusAtlas.FloatAtlas

/-!
Ten importable Emporer endpoints. In namespace EmporerAllDimensions.TorusTwo.Atlas,
each *_endpoint theorem gives constrained Fourier coefficients, exact physical
readback, an explicit Schwartz lift and a second lift with the same projection
for every d ≥ 2 and every input of sixteen real numbers.

The separate FloatAtlas module supplies executable binary64 samples for the
renderer. Agreement with the browser is checked numerically. These tests do
not formally identify floating-point evaluation with real arithmetic.
-/
