import BtcLean.Impl.ISA.LoopGiven
import BtcLean.Impl.ISA.LoopScriptCode
import BtcLean.Impl.ISA.LoopWrap
import BtcLean.Impl.ISA.X86.LoopWitnessGiven

/-!
  # What the script of a witness program needs in btcd's x86-64 loop

  The signature opcodes hash other data in a version-zero witness program than
  under the legacy rules. This record joins the additional code, the additional
  library calls and the additional values of the engine.

  Checked claims:
  * The record survives a larger fee and a deeper stack.
  * It supplies what the signature opcodes need in a witness program.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Script (SpendContext)

/-- The loop runs the script of a version-zero witness program. -/
structure WitnessNeeds (j : Job) (lib : Library) (f : Fees) (ctx : SpendContext) : Prop where
  /-- The code of the witness signature hash. -/
  image : ∀ I m, j.extra I m → WitnessImage j.p I m
  /-- The amount and the cached hashes. -/
  given : ∀ I m, j.extra I m → WitnessGiven j.p ctx j.pl.vm I m
  /-- The wire writers. -/
  wires : WireCalls j.p lib j.H f.stack f.wire
  /-- The digest behind the wire writers. -/
  sums : ShaCalls j.p lib j.H f.stack f.wire
  /-- The script code of a signature opcode is no P2WPKH program. -/
  running : ∀ need fee v m, Given { j with need, fee } v m → ¬Bare v.op →
    ¬WitnessScriptCode.KeyHash (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter)))

variable {j : Job} {lib : Library} {f : Fees} {ctx : SpendContext} {F k : Nat} {mark : Word}
  {v : Visit} {m : Memory} {I : Word → Prop}

/-- More heap and more stack do no harm. -/
theorem WitnessNeeds.raise (h : WitnessNeeds j lib f ctx) :
    WitnessNeeds ((j.pay F).under k) lib f ctx :=
  ⟨h.image, h.given, h.wires, h.sums, h.running⟩

/-- The script code of a signature opcode is no P2WPKH program. -/
theorem WitnessNeeds.other (h : WitnessNeeds j lib f ctx) (v : Visit) (m : Memory)
    (given : Given j v m) (bare : ¬Bare v.op) :
    ¬WitnessScriptCode.KeyHash (j.ctx.script.drop (v.st.codeSeparator.elim 0 (·.byteAfter))) :=
  h.running j.need j.fee v m given bare

/-- What the signature opcodes need in a witness program. -/
theorem WitnessNeeds.segwit (h : WitnessNeeds j lib f ctx)
    (spend : SpendGiven j.p ctx j.pl.vm I m mark) (r : Runtime j.p lib j.H f)
    (user : Canonical j.p) (extra : j.extra I m) :
    SegwitGiven j.p lib j.H f.stack f.wire I ctx j.pl.vm m :=
  (h.given I m extra).segwit (h.image I m extra) spend r user h.wires h.sums

end BtcLean.Impl.ISA.X86.Loop
