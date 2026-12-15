module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The complex matrices used for the Cartan cubic -/

@[expose] public section

namespace EndpointFN.Cartan

/-- Ambient matrix algebra for the traceless Hermitian model. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

end EndpointFN.Cartan

end
