import BtcLean.Impl.ISA.X86.VerifyUnlockDigestLeave

/-!
  # The checker operands after ordinary signature hashing

    The checker result lies inside its own stack frame above the hash
  routine. The remainder of that frame includes the live key and the
  shortened signature header. Both must survive all nested calls.

  Checked claims:
  * Only the serialization frame and the checker result can change after dispatch.
  * The restored pointers name the original key and the signature without its method.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {tag script lock method : Memory}

open Core.SequencePool (payload)

/-- Two disjoint regions cover the entire admitted serializer and
digest writes, leaving the checker header between them untouched. -/
def DigestChanges (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead (scratchAt (countLink true)) 4944 a n →
    DisjointRead digestBuffer 32 a n → readLE heap a n = readLE m a n

/-- The complete SHA caller frame and the result are the only
possible changes between method dispatch and the return guard. -/
theorem DigestWrites.changes (h : DigestWrites s.mem r.mem)
    (before : SerializerFrame d.mem s.mem) : DigestChanges d.mem r.mem := by
  intro a n low dst
  exact (h _ _ (low.storeField 112 4104 (by decide))
    (low.storeField 4840 104 (by decide)) dst).trans (before a n low)

/-- Any byte outside both areas retains its value through the caller
and all admitted service writes. -/
theorem DigestChanges.byte {a : Word} (h : DigestChanges m heap)
    (lo : DisjointRead (scratchAt (countLink true)) 4944 a n)
    (dst : DisjointRead digestBuffer 32 a n) (fit : j < n) :
    heap (a + word j) = m (a + word j) := by
  have eq := h _ _ (lo.field j 1 fit) (dst.field j 1 fit)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The restored R13 still names the original shortened signature
and R15 points at all bytes of the second push. -/
theorem DigestChanges.operandsAt {method : UInt8}
    (h : DigestChanges d.mem out.mem)
    (decision : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (ret : Restored permissions t r out)
    (bound : signature.length ≤ 520) (shape : Spend.HasKeyShape key) :
    Core.Output.Holds out.mem (out.regs 13) (payload 4)
      (payload 4 + word signature.length) signature.dropLast ∧
      ∀ j, ∀ hj : j < key.length, out.mem (out.regs 15 + word j) = key[j].toBitVec := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := decision.entry.reached.path
  rw [ret.kept.2.2.2.1, call.call.saved.2.2.2.2.1, ret.kept.2.2.2.2.2]
  have header : DisjointRead (scratchAt (countLink true)) 4944 (checkerSP + 16) 24 :=
    separate (by decide) (by decide) (by decide)
  have below : DisjointRead digestBuffer 32 (checkerSP + 16) 24 :=
    separate (by decide) (by decide) (by decide)
  have shorter := decision.shorter bound
  refine ⟨⟨shorter.1.after (fun j hj => h _ _ (header.field j 8 hj) (below.field j 8 hj)),
    ?_⟩, ?_⟩
  · intro j hj
    have fit : j < 520 := by rw [List.length_dropLast] at hj; omega
    exact (h.byte (a := payload 4) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) fit).trans (shorter.2 j hj)
  have saved : DisjointRead hashSP 792 (t.regs 15) 65 := by
    rw [call.args.2.1]
    exact separate (by decide) (by decide) (by decide)
  have fit : key.length ≤ 65 := by
    by_contra bad
    exact Spend.badShape_of_length (by omega) (by omega) shape
  intro j hj
  refine (h.byte (a := t.regs 15) ?_ ?_ (hj.trans_le fit)).trans
    ((decision.choice.frame.byte saved (hj.trans_le fit)).trans
      (decision.entry.reached.localKey j hj))
  all_goals rw [call.args.2.1]; exact separate (by decide) (by decide) (by decide)

/-- The method-one caller retains the shortened signature and complete key. -/
theorem DigestChanges.operands
    (h : DigestChanges d.mem out.mem)
    (decision : LegacyDecision tx i coin hash signature key ptr address array 1 v u t d)
    (ret : Restored permissions t r out)
    (bound : signature.length ≤ 520) (shape : Spend.HasKeyShape key) :
    Core.Output.Holds out.mem (out.regs 13) (payload 4)
      (payload 4 + word signature.length) signature.dropLast ∧
      ∀ j, ∀ hj : j < key.length, out.mem (out.regs 15 + word j) = key[j].toBitVec :=
  h.operandsAt decision ret bound shape

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
