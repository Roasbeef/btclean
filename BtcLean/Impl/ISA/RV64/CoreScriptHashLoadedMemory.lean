import BtcLean.Impl.ISA.RV64.CoreEvalHelpers
import BtcLean.Impl.ISA.RV64.CoreEvalLinked
import BtcLean.Impl.ISA.RV64.CoreEvalNumeric
import BtcLean.Impl.ISA.RV64.CoreScriptHashLoadedLayout
import BtcLean.Impl.ISA.RV64.CoreSecpMapped

/-!
  # What the loaded memory holds

  Checked claims:
  * The functions of the interpreter, of its opcode handlers, of the
    signature check and of the curve library are mapped and can be executed.
  * Listed words and constants have their values.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment interval separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data SecpMapped)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {m : Memory} {empty : Bool} {sig pk : List UInt8}
  {a v : Word} {n j : Nat} {code : Array (BitVec 8)}

/-- The stack of the call with the status word above it. -/
def stack : Word × Nat := (0x17470, 0x10e64)

/-- The caller's own memory is in use. -/
def Reserved (H : Heap (Data permissions)) (m : Memory) : Prop :=
  ∀ x : Word, x.toNat < 0x90000000 → H.taken m x

/-- So is each range of it. -/
theorem Reserved.owned (held : Reserved H m) (fit : a.toNat + n ≤ 0x90000000) :
    H.Owned m a n := fun i lt => held _ (by
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega)

/-- A range below or above the stack is apart from it. -/
theorem apart (side : a.toNat + n ≤ 0x17470 ∨ 0x282d4 ≤ a.toNat) (fit : a.toNat + n ≤ 2 ^ 64) :
    Apart stack (a, n) :=
  .of_reads (separate (by decide) fit side.symm)

/-- The low part of the memory can be read. -/
theorem readable (fit : a.toNat + n ≤ 0x1000000)
    (pos : 0 < a.toNat := by decide +kernel) : Span permissions.readable a n :=
  interval (by omega) fun _ lo hi => .inl ⟨pos.trans_le lo, hi.trans_le fit⟩

/-- An aligned word of it can be read. -/
theorem access (even : a.toNat % n = 0) (fit : a.toNat + n ≤ 0x1000000)
    (pos : 0 < a.toNat := by decide +kernel) : DataAccess permissions.readable a n :=
  ⟨even, readable fit pos⟩

/-- A listed function can be executed. -/
theorem executable (listed : (a, code) ∈ codes)
    (ok : a.toNat % 2 = 0 ∧ 0x60000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x1000000) :
    TextAccess permissions a code.size :=
  ⟨ok.1, interval (by omega) fun _ lo hi =>
    ⟨ok.2.1.trans lo, hi.trans_le ok.2.2, .inl ⟨_, List.mem_append_left _ listed, lo, hi⟩⟩⟩

/-- So can the two functions behind an exception. -/
theorem throwExecutable (listed : (a, code) ∈ throwCodes)
    (ok : a.toNat % 2 = 0 ∧ 0x60000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x1000000) :
    TextAccess permissions a code.size :=
  ⟨ok.1, interval (by omega) fun _ lo hi =>
    ⟨ok.2.1.trans lo, hi.trans_le ok.2.2, .inl ⟨_,
      List.mem_append_right _ (List.mem_append_left _ listed), lo, hi⟩⟩⟩

/-- So can the functions of the signature cache. -/
theorem cacheExecutable (listed : (a, code) ∈ cacheCodes)
    (ok : a.toNat % 2 = 0 ∧ 0x60000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x1000000) :
    TextAccess permissions a code.size :=
  ⟨ok.1, interval (by omega) fun _ lo hi =>
    ⟨ok.2.1.trans lo, hi.trans_le ok.2.2, .inl ⟨_,
      List.mem_append_right _ (List.mem_append_right _ listed), lo, hi⟩⟩⟩

/-- A listed word has its value. -/
theorem field (small : pk.length ≤ 10000) (listed : (parts empty pk)[j]? = some (.field a v))
    (gap : Core.LongUnlock.Away a 8) :
    readLE (memory m empty sig pk) a 8 = v :=
  (Core.LongUnlock.frame gap).trans (Core.Legacy.Loader.readField (ordered small) listed
    (Core.SplitScript.apart ⟨gap.1, gap.2.1⟩))

/-- A listed image is mapped. -/
theorem image (small : pk.length ≤ 10000) (listed : (parts empty pk)[j]? = some (.image a code))
    (gap : Core.LongUnlock.Away a code.size) :
    Mapped a code (memory m empty sig pk) :=
  Core.LongUnlock.mapped gap (Core.Legacy.Loader.mapped (ordered small) listed
    (Core.SplitScript.apart ⟨gap.1, gap.2.1⟩))

/-- A read of a listed image gives the number that its bytes encode. -/
theorem constant (small : pk.length ≤ 10000)
    (listed : (parts empty pk)[j]? = some (.image a code))
    (gap : Core.LongUnlock.Away a code.size)
    (size : n ≤ code.size) (value : readLE (fun x => code[x.toNat]!) 0 n = v) (few : n ≤ 8) :
    readLE (memory m empty sig pk) a n = v := by
  have bytes := image (m := m) (sig := sig) small listed gap
  rw [← value]
  clear value listed gap
  induction n with
  | zero => rfl
  | succ n ih =>
    have at_ : ((0 : Word) + BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0 : Word).toNat = 0 from rfl]
      omega
    rw [readLE, readLE, ih (by omega) (by omega), bytes n (by omega), at_]

/-- The functions of the interpreter. -/
theorem interpreter (small : pk.length ≤ 10000) :
    CoreEval.Linked permissions (memory m empty sig pk) := fun k => by
  have listed : (parts empty pk)[imageIndex k.base]? = some (.image k.base k.image) := by
    cases k <;> rfl
  refine ⟨image small listed ?_, executable ?_ ?_⟩
  · cases k <;> decide +kernel
  · cases k <;> simp [codes]
  · cases k <;> decide +kernel

/-- The helpers of the opcode handlers. -/
theorem helpers (small : pk.length ≤ 10000) :
    CoreEval.StackHelpers permissions (memory m empty sig pk) := fun k => by
  have listed : (parts empty pk)[imageIndex k.base]? = some (.image k.base k.image) := by
    cases k <;> rfl
  refine ⟨image small listed ?_, executable ?_ ?_⟩
  · cases k <;> decide +kernel
  · cases k <;> simp [codes]
  · cases k <;> decide +kernel

/-- The two timelock functions. -/
theorem timelockCode (small : pk.length ≤ 10000) :
    CoreEval.TimelockCode permissions (memory m empty sig pk) := fun k => by
  have listed : (parts empty pk)[imageIndex k.base]? = some (.image k.base k.image) := by
    cases k <;> rfl
  refine ⟨image small listed ?_, executable ?_ ?_⟩
  · cases k <;> decide +kernel
  · cases k <;> simp [codes]
  · cases k <;> decide +kernel

/-- The function that writes a number as bytes. -/
theorem writer (small : pk.length ≤ 10000) :
    CoreEval.WriterLinked permissions (memory m empty sig pk) :=
  ⟨image (j := imageIndex coreRV64ScriptNumBase) small rfl (by decide +kernel),
    executable (by simp [codes]) (by decide +kernel)⟩

/-- The function that moves a byte vector onto the script stack. -/
theorem mover (small : pk.length ≤ 10000) :
    CoreEval.MoveLinked permissions (memory m empty sig pk) :=
  ⟨image (j := imageIndex coreRV64StackMoveBase) small rfl (by decide +kernel),
    executable (by simp [codes]) (by decide +kernel)⟩

/-- The functions of the signature check. -/
theorem helper (small : pk.length ≤ 10000) :
    CoreSpend.Linked permissions (memory m empty sig pk) := fun k => by
  have listed : (parts empty pk)[imageIndex k.base]? = some (.image k.base k.image) := by
    cases k <;> rfl
  refine ⟨image small listed ?_, executable ?_ ?_⟩
  · cases k <;> decide +kernel
  · cases k <;> simp [codes]
  · cases k <;> decide +kernel

/-- The curve functions and their context. -/
theorem curve (small : pk.length ≤ 10000) :
    SecpMapped permissions (memory m empty sig pk) where
  code k := by
    have listed : (parts empty pk)[imageIndex k.base]? = some (.image k.base k.image) := by
      cases k <;> rfl
    refine ⟨image small listed ?_, executable ?_ ?_⟩
    · cases k <;> decide +kernel
    · cases k <;> simp [codes]
    · cases k <;> decide +kernel
  entry := field (j := imageIndex CoreSpend.contextEntry) small rfl (by decide)
  entryRead := access (by decide) (by decide)
  slot := field (j := imageIndex coreRV64SecpContextSlotBase) small rfl (by decide)
  slotRead := access (by decide) (by decide)
  context := image (j := imageIndex coreRV64SecpContextBase) small rfl (by decide +kernel)
  contextRead := readable (by decide +kernel)

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
