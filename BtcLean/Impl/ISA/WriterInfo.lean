import BtcLean.Impl.Btcd.RiscV.Text
import BtcLean.Impl.ISA.LegacySerializerImages

/-!
  # The pinned hash methods and the writer assertion

  The hash interface contains the concrete type and its Write method.
  A separate use of io.Writer identifies the target of the assertion.
  The descriptor gives the initial cache address. Its contents belong
  to the starting memory.

  Checked claims:
  * The pointer descriptor and the hash table agree on the type hash.
  * The three method slots point to Reset, Sum and Write.
  * The assertion names the same interface as the linked writer table.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

variable {m : Memory}

/-- The installed digest methods and the writer assertion agree on
the concrete pointer type, writer interface and initial cache location. -/
structure WriterInfo (m : Memory)
    (pointer writer hashTab writerTab assertion empty resetPC sumPC writePC : Word) : Prop where
  /-- The hash interface carries a pointer to the digest. -/
  concrete : readLE m (hashTab + 8) 8 = pointer
  /-- The lookup uses the hash stored in the concrete descriptor. -/
  hash : readLE m (hashTab + 16) 4 = readLE m (pointer + 16) 4
  /-- The Reset slot points at the linked implementation. -/
  reset : readLE m (hashTab + 32) 8 = resetPC
  /-- The Sum slot points at the linked implementation. -/
  sum : readLE m (hashTab + 48) 8 = sumPC
  /-- The Write slot points at the linked implementation. -/
  write : readLE m (hashTab + 56) 8 = writePC
  /-- The existing writer table identifies the target interface. -/
  writerTable : readLE m writerTab 8 = writer
  /-- A writer interface occupies two words. -/
  size : readLE m writer 8 = 16
  /-- The target descriptor has interface kind. -/
  kind : readLE m (writer + 23) 1 = 20
  /-- The original assertion points to the zero-initialized cache. -/
  cache : readLE m assertion 8 = empty
  /-- The assertion requests the writer interface. -/
  target : readLE m (assertion + 8) 8 = writer
  /-- The assertion may return a nil result on failure. -/
  canFail : readLE m (assertion + 16) 1 = 1

/-- Five mapped symbols with the specified widths and fields supply
the writer request and all three hash methods in program memory. -/
theorem WriterInfo.of_mapped
    {pointer writer hashTab writerTab assertion empty resetPC sumPC writePC : Word}
    {p w h t a : Array (BitVec 8)} (ptr : Text.Mapped pointer p m)
    (iface : Text.Mapped writer w m) (methods : Text.Mapped hashTab h m)
    (existing : Text.Mapped writerTab t m) (descriptor : Text.Mapped assertion a m)
    (sizes : p.size = 56 ∧ w.size = 24 ∧ h.size = 64 ∧ t.size = 32 ∧ a.size = 24)
    (data : readLE (Text.text hashTab h) (hashTab + 8) 8 = pointer ∧
      readLE (Text.text hashTab h) (hashTab + 16) 4 =
        readLE (Text.text pointer p) (pointer + 16) 4 ∧
      readLE (Text.text hashTab h) (hashTab + 32) 8 = resetPC ∧
      readLE (Text.text hashTab h) (hashTab + 48) 8 = sumPC ∧
      readLE (Text.text hashTab h) (hashTab + 56) 8 = writePC ∧
      readLE (Text.text writerTab t) writerTab 8 = writer ∧
      readLE (Text.text writer w) writer 8 = 16 ∧
      readLE (Text.text writer w) (writer + 23) 1 = 20 ∧
      readLE (Text.text assertion a) assertion 8 = empty ∧
      readLE (Text.text assertion a) (assertion + 8) 8 = writer ∧
      readLE (Text.text assertion a) (assertion + 16) 1 = 1) :
    WriterInfo m pointer writer hashTab writerTab assertion empty resetPC sumPC writePC := by
  obtain ⟨ps, ws, hs, ts, dsSize⟩ := sizes
  obtain ⟨tag, key, reset, sum, write, tab, len, kind, cache, target, fail⟩ := data
  have ht := Text.readText (by omega) methods
  have wt := Text.readText (by omega) iface
  have ds := Text.readText (by omega) descriptor
  have first := Text.readText (by omega) existing 0 8 (by omega)
  have start := wt 0 8 (by omega)
  have slot := ds 0 8 (by omega)
  rw [show writerTab + BitVec.ofNat 64 0 = writerTab from BitVec.add_zero _] at first
  rw [show writer + BitVec.ofNat 64 0 = writer from BitVec.add_zero _] at start
  rw [show assertion + BitVec.ofNat 64 0 = assertion from BitVec.add_zero _] at slot
  exact ⟨(ht 8 8 (by omega)).trans tag,
    (ht 16 4 (by omega)).trans (key.trans (Text.readText (by omega) ptr 16 4 (by omega)).symm),
    (ht 32 8 (by omega)).trans reset, (ht 48 8 (by omega)).trans sum,
    (ht 56 8 (by omega)).trans write, first.trans tab, start.trans len,
    (wt 23 1 (by omega)).trans kind, slot.trans cache,
    (ds 8 8 (by omega)).trans target, (ds 16 1 (by omega)).trans fail⟩

/-- The five x86-64 images supply all hash methods and the writer request. -/
theorem WriterInfo.amd64
    (pointer : Text.Mapped btcdAMD64ShaDigestPointerTypeBase btcdAMD64ShaDigestPointerType m)
    (writer : Text.Mapped btcdAMD64WriterTypeBase btcdAMD64WriterType m)
    (hashTab : Text.Mapped btcdAMD64HashITabBase btcdAMD64HashITab m)
    (writerTab : Text.Mapped btcdAMD64WriterITabBase btcdAMD64WriterITab m)
    (assertion : Text.Mapped btcdAMD64WriterAssertBase btcdAMD64WriterAssert m) :
    WriterInfo m btcdAMD64ShaDigestPointerTypeBase btcdAMD64WriterTypeBase btcdAMD64HashITabBase
      btcdAMD64WriterITabBase btcdAMD64WriterAssertBase btcdAMD64EmptyAssertCache
      btcdAMD64ShaResetBase btcdAMD64ShaSumBase btcdAMD64ShaWriteBase :=
  of_mapped pointer writer hashTab writerTab assertion (by decide +kernel) (by decide +kernel)

/-- The five RV64 images supply all hash methods and the writer request. -/
theorem WriterInfo.rv64
    (pointer : Text.Mapped btcdRV64ShaDigestPointerTypeBase btcdRV64ShaDigestPointerType m)
    (writer : Text.Mapped btcdRV64WriterTypeBase btcdRV64WriterType m)
    (hashTab : Text.Mapped btcdRV64HashITabBase btcdRV64HashITab m)
    (writerTab : Text.Mapped btcdRV64WriterITabBase btcdRV64WriterITab m)
    (assertion : Text.Mapped btcdRV64WriterAssertBase btcdRV64WriterAssert m) :
    WriterInfo m btcdRV64ShaDigestPointerTypeBase btcdRV64WriterTypeBase btcdRV64HashITabBase
      btcdRV64WriterITabBase btcdRV64WriterAssertBase btcdRV64EmptyAssertCache
      btcdRV64ShaResetBase btcdRV64ShaSumBase btcdRV64ShaWriteBase :=
  of_mapped pointer writer hashTab writerTab assertion (by decide +kernel) (by decide +kernel)

end BtcLean.Impl.ISA
