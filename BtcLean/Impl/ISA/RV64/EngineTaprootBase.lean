import BtcLean.Impl.ISA.LeafBase
import BtcLean.Impl.ISA.RV64.EngineCalled
import BtcLean.Impl.ISA.RV64.KeyPathCopied

/-!
  # The arguments of the signature hash in a new engine on RV64

  The engine has a copy of the header of the transaction, the pointer to the hashes, the index of
  the signed input and the slice with the table of spent outputs.

  Checked claims:
  * `EngineCaller.leaf_base`: if the hashes and the table belong to the transaction of the caller,
    then the engine has the arguments of the signature hash for every hash type.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (given_copied)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (Given engineArgs)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- The inputs of verifyWitnessProgram for a Taproot spend: the inputs `K` of Execute and the first
128 bytes of the engine. -/
def coreInputs (K : Word → Prop) (vm x : Word) : Prop := K x ∨ Hits (vm, 128) x

variable {p : Permissions} {live I K : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room i count most : Nat} {m : Memory} {r : Nat → Word} {old vm pair main alt n q x : Word}
  {sig pk : List UInt8} {flags : Script.Flags} {ctx : SpendContext} {s : State} {hash : Bool}
  {g : Fin 4 → Word}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

/-- The new engine has the arguments of the signature hash. The hashes are at `x`, and the table of
spent outputs is at `q` and has `n` entries. -/
theorem EngineCaller.leaf_base
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (ret : Rested hash g I vm pair main alt r x m at_.script (word sig.length) at_.cap s)
    (arrival : Arrival p H a (r 27) K vm pair main alt s.mem) (wide : ∀ y, I y → K y)
    (slice : readLE s.mem (vm + 104) 8 = q ∧ readLE s.mem (vm + 112) 8 = n)
    (args : ∀ kind : UInt8, Given p K s.mem ⟨x, kind.toUInt32, r 13, r 14, q, n⟩ kind ctx.index
      ctx.spentOutputs most) (enough : 520 ≤ most) :
    LeafBase p (coreInputs K vm) s.mem vm ctx most := by
  have fields := ret.fields
  have byte (y : Word) (seen : ISA.Multisig.Seen p I y) : s.mem y = m y := ret.same y seen.2
  have checks := (h.inside ret arrival wide (taken_covers wide)).checks
  have moved : Spend.TxRead.SameHeader s.mem (r 13) (vm + 8) := fun k => by
    have lt := k.isLt
    refine Eq.trans ?_ (Spend.TxRead.Spans.keep byte
      (h.spans.header.field (8 * k.val) 8 (by omega))).symm
    refine Eq.trans ?_ (fields.tx k)
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  have own (off k : Nat) (fits : off + k ≤ 128) :
      Span (ISA.Multisig.Seen p (coreInputs K vm)) (vm + word off) k :=
    ⟨(arrival.engine.read.field off k (by omega)).1, fun j hj =>
      ⟨(arrival.engine.read.field off k (by omega)).2 j hj, .inr (by
        have := hits_offset (a := vm) (n := 128) (i := off + j) (by omega)
        rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc] at this)⟩⟩
  exact {
    fields := own 72 56 (by decide)
    cache := checks.cache
    body := checks.body
    hash := fun kind => by
      have here := (args kind).kept (fun _ _ => rfl) (J := coreInputs K vm) fun _ => .inl
      have there := given_copied here moved (own 8 64 (by decide)) checks.lined.header
      have eq : engineArgs s.mem vm kind = ⟨x, kind.toUInt32, vm + 8, r 14, q, n⟩ := by
        simp only [engineArgs, ret.caches.2.1, slice.1, slice.2,
          show readLE s.mem (vm + 72) 8 = r 14 from fields.index]
      rw [eq]
      exact there
    most := enough }

end BtcLean.Impl.ISA.RV64.NewEngine
