import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptArea

/-!
  # GetScriptOp inside RV64 SignatureHash

  Both scans pass a null data pointer. The reader loads its own
  resolved process guard and reads the remaining suffix
  through the actual end pointer supplied in x11.

  Checked claims:
  * The iterator, opcode field and reader scratch all have permissions.
  * The checked GetScriptOp execution returns the actual token result.
  * This includes the empty suffix with no extra byte read.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {base ptr address array : Word} {key : List UInt8} {method : UInt8}


variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The exact suffix gives both the bound for every reader load
and the separation of its outputs from the loaded code. -/
theorem scanEntry (source : ScriptSource script code base entry)
    (writes : PubWrites entry.mem m) (call : ScanCall base second code.length r)
    (fit : pos ≤ code.length)
    (cursor : readLE m (hashFrame + 168) 8 = scriptAt base pos) :
    (GetOp.area r).Entry 112 coreRV64GetOpBase coreRV64GetOp m
      (scriptAt base pos) (r 11) (code.drop pos) := by
  rw [call.area, call.2.2.2.1]
  obtain ⟨it, dst, sep, a, b, c⟩ := scanArea_fields source.held.1
  refine ⟨it, dst, sep, ⟨away (by decide +kernel), away (by decide +kernel),
    away (by decide +kernel)⟩, (writes.image source.image).mapped source.size
    (imageIndex coreRV64GetOpBase) rfl (by decide +kernel), ?_,
    (source.ready writes fit).2, cursor⟩
  have len : pos + (code.drop pos).length ≤ code.length := by rw [List.length_drop]; omega
  have at' : scriptAt base pos = scriptAt base 0 + word pos := by
    rw [← scriptAt_add, Nat.zero_add]
  rw [at']
  exact ⟨a.field pos _ len, b.field pos _ len, c.field pos _ len⟩

/-- All reader accesses are permitted for the precise suffix,
including an iterator equal to the script end. -/
theorem scanAccess (source : ScriptSource script code base entry)
    (writes : PubWrites entry.mem m) (call : ScanCall base second code.length r)
    (fit : pos ≤ code.length) :
    GetOp.ReaderAccess permissions coreRV64GetOpBase r m (scriptAt base pos)
      (code.drop pos).length := by
  have len := List.length_drop (i := pos) (l := code)
  have address : GetOp.guardAddress coreRV64GetOpBase m = 0x6028 :=
    (writes.image source.image).field (base := 0xd04a98) source.size rfl (by decide)
  exact ⟨executable .reader (by decide +kernel), access (by decide),
    by rw [address]; exact access (by decide),
    by rw [call.area]; exact readable (by decide),
    by rw [call.area]; exact writable (by decide) (by decide),
    by rw [call.area]; decide,
    source.held.1.readable (by omega),
    by rw [call.2.2.1]; exact access (by decide),
    by rw [call.2.2.1]; exact writableAt (by decide),
    by rw [call.2.2.2.2.1]; exact writableAt (by decide)⟩

/-- The loaded reader returns to the active scan, with the exact
result of parsing the current suffix and no unrelated writes. -/
theorem scanRead (source : ScriptSource script code base entry)
    (writes : PubWrites entry.mem m) (call : ScanCall base second code.length r)
    (fit : pos ≤ code.length)
    (cursor : readLE m (hashFrame + 168) 8 = scriptAt base pos) :
    CheckedArrives permissions ⟨coreRV64GetOpBase, r, m⟩ fun t =>
      t.pc = scanLink code.length second ∧ ParserKept r t.regs ∧ scanArea.Preserved 112 m t.mem ∧
      Core.ReadResult (code.drop pos) (scriptAt base pos) (readLE t.mem (hashFrame + 168) 8)
        (readLE t.mem (hashFrame + 156) 4) (t.regs 10) := by
  have address : GetOp.guardAddress coreRV64GetOpBase m = 0x6028 :=
    (writes.image source.image).field (base := 0xd04a98) source.size rfl (by decide)
  obtain ⟨_, t, path, _, jump, dest, abi, keep, res⟩ :=
    GetOp.checked_getScriptOp (scanEntry source writes call fit cursor)
      (by rw [call.area]; exact away (by decide))
      (by rw [call.area, address]; exact ⟨away (by decide), away (by decide), away (by decide)⟩)
      (scanAccess source writes call fit) call.aligned call.2.2.2.2.2
  rw [call.area] at keep
  rw [call.2.2.1, call.2.2.2.2.1] at res
  exact ⟨t, path.tail jump, dest.trans call.1, scanKept abi, keep, res⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
