import BtcLean.Impl.ISA.RV64.VerifyKeyHashBuilder
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteInputs
import BtcLean.Impl.ISA.RV64.EvalInitialPublished

/-!
  # Core RV64 CHECKSIG on a null signature vector

  The first stack slot has a header and no allocated payload. Its two
  zero pointers and the public key remain readable across the helper's
  private writes, including the nested FindAndDelete and checker calls.

  Checked claims:
  * Both pointer pairs and the first key byte come from the reached stack.
  * Only the public key needs an independent payload allocation.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked signature helper has the two actual slot headers,
its original caller and the measured script and checker arguments. -/
structure NullSigCall (hash key : List UInt8) (address array : Word)
    (s t : State) (bits : Word) : Prop where
  /-- The caller issued the helper call with the linked continuation. -/
  args : SigArgs s.mem array (s.regs 21) t
  /-- The checker, base version and flags are those of this invocation. -/
  context : SigContext t bits
  /-- The locking program and all helper code are still resident. -/
  image : ImageAt hash t.mem
  /-- The first header is null and the second holds the public key. -/
  store : Eval.Payload.Initial.Slots permissions live t.mem (sp + 56)
    [(0, []), (address, key)] array 4 (reader 20) 20
  /-- The guard cell points to the caller's canary. -/
  cell : readLE t.mem 0xd04a98 8 = 0x6028
  /-- The guard has the original value. -/
  guard : readLE t.mem 0x6028 8 = 0xc0ffee

/-- Writes confined to the helper frames preserve all occupied slots. -/
theorem NullSigCall.entries (h : NullSigCall hash key address array s t bits)
    (frame : Framed t.mem m deleteScratch 576) :
    Eval.Payload.Initial.Entries permissions live m array 4 [(0, []), (address, key)] :=
  h.store.afterReads fun _ _ _ apart => frame _ _ (apart _ _ (kept (by decide)))

/-- The first vector has two readable null pointers after the helper's writes. -/
theorem NullSigCall.header (h : NullSigCall hash key address array s t bits)
    (frame : Framed t.mem m deleteScratch 576) : SignatureHeader m array 0 0 := by
  obtain ⟨contents, _, slots⟩ := h.entries frame
  have align : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have read := slots.1.2.1
  exact ⟨contents.head.1.1, contents.head.1.2.1,
    ⟨align, by simpa using read.field 0 8 (by decide)⟩,
    Spend.rvSlot read align (by decide) (by decide) (by decide)⟩

/-- The second header still points to the entire original key. -/
theorem NullSigCall.keyHeader (h : NullSigCall hash key address array s t bits)
    (frame : Framed t.mem m deleteScratch 576) :
    SignatureHeader m (array + 24) address key.length := by
  obtain ⟨contents, _, slots⟩ := h.entries frame
  have align : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have read := slots.1.2.1
  have second := contents.tail.head.1
  refine ⟨second.1, second.2.1,
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [BitVec.add_assoc]
  exact Spend.rvSlot read align (by decide) (by decide) (by decide)

/-- A nonempty key supplies its actual tag and the permission to read it. -/
theorem NullSigCall.keyTag {tag : UInt8} {rest : List UInt8}
    (h : NullSigCall hash (tag :: rest) address array s t bits)
    (frame : Framed t.mem m deleteScratch 576) (bound : (tag :: rest).length ≤ 520) :
    DataAccess permissions.readable address 1 ∧ readLE m address 1 = word tag.toNat := by
  obtain ⟨contents, owned, _⟩ := h.entries frame
  have pos : 0 < (tag :: rest).length := by simp
  have fresh := owned.fresh (ptr := address) (by simp) pos
  have fits := fresh.2.2.2.1
  have source : Core.ScriptRange m address (address + word (tag :: rest).length)
      (tag :: rest) := by
    refine ⟨?_, by omega, contents.tail.head.2⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (tag :: rest).length < 2 ^ 64), Nat.mod_eq_of_lt fits]
  exact ⟨⟨Nat.mod_one _, by simpa using fresh.1.2.1.field 0 1 (by omega)⟩, source.opcode⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
