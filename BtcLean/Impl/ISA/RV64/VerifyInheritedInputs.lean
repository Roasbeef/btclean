import BtcLean.Impl.ISA.RV64.VerifyLegacy
import BtcLean.Impl.ISA.RV64.VerifyStackNops

/-!
  # Restoring script and dispatch data across allocation

  The first interpreter can change memory outside its live set.
  The second must recover the script object, its bytes, the token
  reader and the two constants used to count the stack.

  Checked claims:
  * A protected script and its linked reader still represent the
    same bytes and cursor bounds after the first interpreter.
  * The dispatch table and inverse of three remain mapped.
  * The full verifier image and resolved import remain loaded.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {bias sp low guard fn canary base data stop obj err : Word} {n : Nat}
  {live remaining : Word → Prop} {bytes : List UInt8}

/-- If the prevector, script bytes and reader image stay live across
allocation, the next call reads the original script and guard cell. -/
theorem Locking.protectedReads (pk : Locking p m base sp err guard obj data stop bytes)
    (write : Span p.writable low 144)
    (object : Protected live sp low err obj 32)
    (script : Protected live sp low err data bytes.length)
    (reader : Span live (base + 0xa50a) coreRV64GetOp.size)
    (cell : Protected live sp low err (base + 0x6bba48#64) 8)
    (keep : ∀ a k, Protected live sp low err a k → readLE heap a k = readLE m a k) :
    Locking p heap base sp err guard obj data stop bytes := by
  refine ⟨?_, ⟨pk.view.span, pk.view.bound, ?_⟩, pk.size, pk.ptr,
    pk.object, pk.script, ?_, pk.text⟩
  · have ptr : readLE heap obj 8 = readLE m obj 8 := by
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        keep _ _ (object.field 0 8 (by decide))
    unfold Storage
    erw [ptr, keep _ _ (object.field 28 4 (by decide))]
    exact pk.storage
  · intro i hi
    have eq := keep _ _ (script.field i 1 (by omega))
    rw [readByte, readByte] at eq
    apply Eq.trans _ (pk.view.contents i hi)
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  · have text := Protected.ofText write pk.reader.exec reader pk.text
    exact { pk.reader with
      code := text.mapped keep pk.reader.code
      cell := ⟨pk.reader.cell.1, (keep _ _ cell).trans pk.reader.cell.2.1, pk.reader.cell.2.2⟩ }

/-- The insertion helper and OP_NOP handler use the same inverse of
three. Protecting the jump table suffices to restore both constants. -/
theorem Numeric.countData (num : Numeric p live m base sp low guard canary r n)
    (table : Protected live sp low (r 15) (base + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (read : DataAccess p.readable (base + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE heap a k = readLE m a k) :
    CountData p heap base sp (r 15) := by
  have eq : base + 460 + 0x2ab2ac#64 = base + 1318 + -0x1a28 + 0x2ac97a#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have inv : Protected live sp low (r 15) (base + 1318 + -0x1a28 + 0x2ac97a#64)
      coreRV64InverseThree.size := ⟨num.stable.inv.1, num.stable.inv.2.1, num.inv⟩
  refine ⟨table.mapped keep num.table, read, ⟨num.tableSafe, num.readerSafe⟩, ?_, ?_, ?_⟩
  · rw [eq]
    exact inv.mapped keep num.move.inv.1
  · rw [eq]
    exact num.move.inv.2.1
  · rw [eq]
    exact ⟨num.inv, inv.reader num.number.stack⟩

/-- Protection of the verifier and its import supplies the full
loaded image at the new interpreter call. -/
theorem Legacy.loaded (h : Legacy p live remaining m bias sp low guard r)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (write : Span p.writable low 144)
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE heap a k = readLE m a k) :
    Loaded p heap bias sp (r 15) fn := by
  have ctx := loaded.context frames
  obtain ⟨body, stub⟩ := h.prefix ctx write
  have full := Protected.ofText write loaded.2.1 (h.verifier.mono h.subset) loaded.2.2.1
  exact ⟨full.mapped keep loaded.1, loaded.2.1, loaded.2.2.1,
    (ctx.protectedReads body stub h.slot keep).library⟩

end BtcLean.Impl.ISA.RV64.Verify
