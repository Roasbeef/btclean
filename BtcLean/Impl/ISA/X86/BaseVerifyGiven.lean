import BtcLean.Impl.ISA.RV64.EcdsaSlice
import BtcLean.Impl.ISA.Spend.BodySized
import BtcLean.Impl.ISA.Spend.ScriptTokens
import BtcLean.Impl.ISA.X86.BaseVerifyCall
import BtcLean.Impl.ISA.X86.GoNested

/-!
  # The inputs of baseSigVerifier.Verify on x86-64

  The method reads the record of the base verifier, the slices that it holds,
  and the transaction and the index in the engine.

  Checked claims:
  * The inputs of the method lie outside its own frame.
  * They are the same after the steps of the method.
-/

namespace BtcLean.Impl.ISA.X86.BaseVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Spend.TxRead (count Spans Sized)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The record at `ptr` describes the check of the signature `sig` under the
key `key` for the script code `code` and the input `index`. The signature
cache of the engine is one that `C` allows. -/
structure Given (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (ptr : Word)
    (c : Call) (code sig key : List UInt8) (method : UInt8) (index : Nat) (C : Word → Prop) :
    Prop where
  /-- The record. -/
  source : Source p H a m ptr 112
  /-- Its fields. -/
  holds : Holds m ptr (c.fields code sig key method)
  /-- The script code. -/
  script : Source p H a m c.src code.length ∧ Stored c.src code m
  /-- The script code is short and fits in its slice. -/
  bound : code.length < 2 ^ 31 ∧ code.length ≤ c.cap ∧ c.cap < 2 ^ 63
  /-- Every opcode of the script code can be read. -/
  parses : Spend.Parses code
  /-- The signature. -/
  signature : Source p H a m c.sig sig.length ∧ Stored c.sig sig m
  /-- The signature without its hash type. -/
  derAt : Slice (Reads p H a m) m c.der (word sig.dropLast.length) c.derCap sig.dropLast
  /-- The public key. -/
  keyAt : Slice (Reads p H a m) m c.key (word key.length) c.keyCap key
  /-- Both are script elements. -/
  short : sig.length ≤ 520 ∧ key.length ≤ 520
  /-- The transaction in the engine. -/
  tx : Spans (Reads p H a m) m (c.vm + 8)
  /-- It is not too large. -/
  sized : Sized m (c.vm + 8)
  /-- The index in the engine. -/
  indexAt : Source p H a m (c.vm + 72) 8 ∧ readLE m (c.vm + 72) 8 = word index
  /-- The signed input exists. -/
  valid : index < count m (c.vm + 8 + 8)
  /-- The signature cache of the engine is one that `C` allows. -/
  cache : Source p H a m (c.vm + 88) 8 ∧ C (readLE m (c.vm + 88) 8)
  /-- With a cache the key does not have 32 bytes, as no parsed ECDSA key has. -/
  parsed : readLE m (c.vm + 88) 8 ≠ 0 → key.length ≠ 32
  /-- The type assertion of the hash call has its cached answer. -/
  cached : writerAssert.Cached p H m

variable {p : Permissions} {H : GoHeap} {a : StackArea} {m start : Memory} {ptr g : Word}
  {c : Call} {code sig key : List UInt8} {method : UInt8} {index k d top : Nat} {I : Word → Prop}
  {C : Word → Prop}

/-- The inputs of a routine are inputs below its frame. -/
theorem Given.within (h : Given p H a m ptr c code sig key method index C)
    (f : GoFrame p H a g I start m) (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    Given p H (a.callee k d top) m ptr c code sig key method index C :=
  have reads {x : Word} (r : Reads p H a m x) : Reads p H (a.callee k d top) m x :=
    r.callee f.held deep fits
  { h with
    source := h.source.callee f.held deep fits
    script := ⟨h.script.1.callee f.held deep fits, h.script.2⟩
    signature := ⟨h.signature.1.callee f.held deep fits, h.signature.2⟩
    derAt := { h.derAt with span := h.derAt.span.mono fun _ => reads }
    keyAt := { h.keyAt with span := h.keyAt.span.mono fun _ => reads }
    tx := h.tx.mono fun _ => reads
    indexAt := ⟨h.indexAt.1.callee f.held deep fits, h.indexAt.2⟩
    cache := ⟨h.cache.1.callee f.held deep fits, h.cache.2⟩ }

/-- The steps of a routine keep its inputs. -/
theorem Given.after {L : Layout} {sp : Word} {depth cost : Nat} {l : Segwit.Fields}
    {heap : Memory} (h : Given p H ⟨sp, depth, L.top⟩ m ptr c code sig key method index C)
    (k : Kept p H L sp g depth I start m l cost heap) :
    Given p H ⟨sp, depth, L.top⟩ heap ptr c code sig key method index C := by
  have bytes {src : Word} {bytes : List UInt8}
      (h : Source p H ⟨sp, depth, L.top⟩ m src bytes.length ∧ Stored src bytes m) :
      Source p H ⟨sp, depth, L.top⟩ heap src bytes.length ∧ Stored src bytes heap :=
    ⟨k.source h.1, fun i hi => (k.same h.1 i hi).trans (h.2 i hi)⟩
  have slice {src len cap : Word} {bytes : List UInt8}
      (h : Slice (Reads p H ⟨sp, depth, L.top⟩ m) m src len cap bytes) :
      Slice (Reads p H ⟨sp, depth, L.top⟩ heap) heap src len cap bytes :=
    { h with
      span := (k.source (Reads.source h.span)).reads
      bytes := fun i hi => (k.same (Reads.source h.span) i hi).trans (h.bytes i hi) }
  have value {a x : Word} (h : Source p H ⟨sp, depth, L.top⟩ m a 8 ∧ readLE m a 8 = x) :
      Source p H ⟨sp, depth, L.top⟩ heap a 8 ∧ readLE heap a 8 = x := by
    have same := k.load h.1 0 8 (by decide)
    rw [BitVec.add_zero] at same
    exact ⟨k.source h.1, same.trans h.2⟩
  have same : ∀ x, Reads p H ⟨sp, depth, L.top⟩ m x → heap x = m x := fun _ => k.byte
  exact {
    source := k.source h.source
    holds := fun q mem => (k.load h.source q.1 q.2.1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> exact of_decide_eq_true rfl)).trans (h.holds q mem)
    script := bytes h.script
    bound := h.bound
    parses := h.parses
    signature := bytes h.signature
    derAt := slice h.derAt
    keyAt := slice h.keyAt
    short := h.short
    tx := k.spans h.tx
    sized := h.sized.kept same h.tx
    indexAt := value h.indexAt
    valid := by
      have eq := congrArg (fun b : TxBody => b.inputs.val.length) (h.tx.body same)
      simp only [Spend.TxRead.body_inputs] at eq
      rw [eq]
      exact h.valid
    cache := by
      have same := k.load h.cache.1 0 8 (by decide)
      rw [BitVec.add_zero] at same
      exact ⟨k.source h.cache.1, same ▸ h.cache.2⟩
    parsed := by
      have same := k.load h.cache.1 0 8 (by decide)
      rw [BitVec.add_zero] at same
      rw [same]
      exact h.parsed
    cached := k.effect.cached h.cached }

end BtcLean.Impl.ISA.X86.BaseVerify
