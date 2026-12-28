import BtcLean.Impl.ISA.X86.EngineImplemented
import BtcLean.Impl.ISA.X86.ModelFar
import BtcLean.Impl.ISA.X86.ModelHashes
import BtcLean.Impl.ISA.X86.ModelLibrary

/-!
  # The example with the linked hash functions of btcd on x86-64

  The example memory also holds the code of SHA-1, SHA-256, RIPEMD-160 and Hash160. The run passes
  through this code, and no contract for a hash function is left. The remaining library is the Go
  runtime with its allocator, and the functions that parse, tweak and check keys and signatures.

  Checked claims:
  * `Agrees.linked`: if btcd gives a verdict in the example with contracts for the hash functions,
    then it gives the same verdict with the linked ones.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.X86.NewEngine (Agrees Implements)
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Serialize

/-- The library of the example without the hash functions. -/
noncomputable def runtime : Library :=
  (tamed permissions heap (Services.loopLibrary arena)).only fun s => ¬HashEntry s

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk sig' : List UInt8} {m : Memory}
  {flags : Script.Flags} {amount cache sc ra script cap : Word} {f : Flags} {verdict : Bool}

/-- The code of the hash functions replaces their contracts. -/
theorem _root_.BtcLean.Impl.ISA.X86.NewEngine.Agrees.linked (l : Fits body i input sig pk)
    (based : Based body i input sig pk m)
    (h : Agrees permissions linkedLibrary Relied Fixed (Lasting Relied old) respond m
      (asking flags i pk amount cache sc) f old tls ra script cap sig' verdict) :
    Implements permissions runtime Relied Fixed (Lasting Relied old) respond m
      (asking flags i pk amount cache sc) f old tls ra script cap sig' verdict := by
  refine NewEngine.Agrees.implements (q := hashShared) h
    (Services.hosts usable user hashShared_looser (fun _ => ?_) trivial fun _ => id)
    (fun heap same => hash_program l fun x mem => ?_) ?_ (fun s t reply => ?_) rfl fun _ => id
  · refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rcases h with write | mine
    · exact user _ (.inr (.inl write))
    have := records mine
    unfold Wide.Canonical
    omega
  · exact (same x (lasting_relied (rooted_lasting mem))).trans
      (based x (by have := mem.2.1; omega) (.inr (by have := mem.1; omega)))
  · unfold Wide.Forward
    simp [asking, registers]
  · obtain rfl := Option.some.inj reply
    exact Services.next_still.2

variable {tx : Tx} {coins : List Coin} {given : Given}

/-- The example with an input script of any size. -/
theorem _root_.BtcLean.Impl.ISA.X86.NewEngine.Agrees.placed (bounds : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (left : input.scriptSig.code.val = sig)
    (short : pk.length ≤ 10000) (fits : Spend.WitnessFits (tx.inputWitness i))
    (h : Agrees permissions linkedLibrary Relied Fixed (Lasting Relied old) respond
      (placed tx.body i input sig pk (tx.inputWitness i) given) (asking flags i pk amount cache sc)
      f old tls ra (place sig) cap sig' verdict) :
    Implements permissions runtime Relied Fixed (Lasting Relied old) respond
      (placed tx.body i input sig pk (tx.inputWitness i) given) (asking flags i pk amount cache sc)
      f old tls ra (place sig) cap sig' verdict := by
  have room := ledge_room fits.count (fits.flatten.trans (by decide))
  by_cases few : sig.length ≤ 10000
  · refine h.linked (fits_of bounds selected left few short) ?_
    unfold Model.placed
    rw [ite_eq_left few]
    exact stocked_based room
  refine h.linked (muted_fits bounds selected short) ?_
  unfold Model.placed
  rw [ite_eq_right few]
  exact distant_based room (left ▸ bounds.script selected)

end BtcLean.Impl.ISA.X86.Model
