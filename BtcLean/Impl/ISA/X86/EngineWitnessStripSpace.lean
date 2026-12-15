import BtcLean.Impl.ISA.X86.EngineWitnessStripView

/-!
  # Framing the separator filter input

  Checked claims:
  * The original result and its capacity fit within readable memory.
  * The ordinary signing prologue and call preserve all result bytes.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

variable {code : List UInt8}

/-- The original pointer has room for the whole returned program,
even at full length. -/
theorem LegacyHashAt.space (entry : LegacyHashAt m body i h bytes method j t u)
    (size : h.length = 20) :
    UserSpan permissions.readable (u.regs 0) (keyHashCode h bytes).length ∧
    DisjointRead (Next.frame stripSP) 352 (u.regs 0) (keyHashCode h bytes).length ∧
    DisjointRead signingSP 304 (u.regs 0) (keyHashCode h bytes).length := by
  rw [entry.extent.1, keyHashCode_length size]
  split <;> exact ⟨readable (by decide), separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

/-- The caller only pushes its link in the nested frame. -/
theorem StripCall.frame (call : StripCall u v k) : StripFrame v.mem k.mem := by
  apply StripFrame.localFrame
  intro a n gap
  rw [call.mem]
  exact DisjointRead.read_store (gap.storeField 200 8 (by decide)) _ _

private theorem argument {len : Word} (actual : ShaReply.argument m ptr len = code) :
    ∀ i (hi : i < code.length), m (ptr + word i) = code[i].toBitVec := by
  subst code
  intro i hi
  simp [ShaReply.argument]

/-- Every argument byte comes from the earlier checked return. -/
theorem StripCall.program (call : StripCall u v k)
    (entry : LegacyHashAt m body i h bytes method j t u) (cut : SigningCut u v 107)
    (size : h.length = 20) (p : Nat) (hp : p < (keyHashCode h bytes).length) :
    k.mem (u.regs 0 + word p) = (keyHashCode h bytes)[p].toBitVec := by
  obtain ⟨_, low, high⟩ := entry.space size
  rw [Framed.byte call.frame low hp, cut.mem, signingSaved_frame.byte high hp]
  exact argument entry.program p hp

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
