import BtcLean.Impl.ISA.X86.OpCheckSigOpcode
import BtcLean.Impl.ISA.X86.OpCheckSigOpened
import BtcLean.Impl.ISA.X86.PayToHashAdopt

/-!
  # The transaction in btcd's engine during a P2SH spend on x86-64

  Checked claims:
  * The engine keeps the transaction, its index and the flags while the scripts
    run.
  * With them a signature check in the redeem script has all its inputs.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend (flagWord)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Sized body count)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

variable {p : Permissions} {H : GoHeap} {vm main x list data g ptr cap : Word} {a : StackArea}
  {n cost : Nat} {I J : Word → Prop} {m heap : Memory} {flags : Script.Flags} {ctx : SpendContext}
  {script sig key bytes : List UInt8} {q : Args} {cur : Cursor}

/-- A readable byte of the inputs or of the transaction in the engine. -/
def Of (p : Permissions) (I : Word → Prop) (vm x : Word) : Prop :=
  p.readable x ∧ (I x ∨ (x - (vm + 8)).toNat < 64)

/-- The engine holds the flags and the transaction of this spend. It has no
signature cache. -/
structure Signs (p : Permissions) (H : GoHeap) (I : Word → Prop) (vm : Word)
    (flags : Script.Flags) (ctx : SpendContext) (m : Memory) : Prop where
  /-- The script flags are the first word. -/
  mask : readLE m vm 4 = flagWord flags
  /-- The transaction. -/
  tx : Spans (Of p I vm) m (vm + 8)
  /-- It is not too large. -/
  sized : Sized m (vm + 8)
  /-- It is the one of the spend. -/
  body : body m (vm + 8) = ctx.tx.body
  /-- The index of the input. -/
  indexAt : readLE m (vm + 72) 8 = word ctx.index
  /-- The input exists. -/
  valid : ctx.index < count m (vm + 8 + 8)
  /-- There is no signature cache. -/
  cache : readLE m (vm + 88) 8 = 0
  /-- The type assertion of the hash call has its cached answer. -/
  cached : writerAssert.Cached p H m

/-- The transaction does not change. -/
theorem Signs.along (h : Signs p H I vm flags ctx m) (t : Trail p H vm I J cost m heap) :
    Signs p H J vm flags ctx heap := by
  have same (x : Word) (mem : Of p I vm x) : heap x = m x := by
    rcases mem.2 with input | inner
    · exact t.same x input
    have := t.engine (8 + (x - (vm + 8)).toNat) 1 (by omega) (by omega) (by omega) (by omega)
    have at_ : vm + word (8 + (x - (vm + 8)).toNat) = x := by
      rw [word, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    rw [at_] at this
    exact Execute.byte_of_read this
  have more (x : Word) (mem : Of p I vm x) : Of p J vm x := ⟨mem.1, mem.2.imp_left (t.more x)⟩
  have eq := h.tx.body same
  exact
    { mask := by simpa [word] using (t.engine 0 4 (by decide) (by decide) (by decide)
        (by decide)).trans (by simpa [word] using h.mask)
      tx := (h.tx.kept same).mono more
      sized := h.sized.kept same h.tx
      body := eq.trans h.body
      indexAt := (t.engine 72 8 (by decide) (by decide) (by decide) (by decide)).trans h.indexAt
      valid := by
        have eq := congrArg (fun b : TxBody => b.inputs.val.length) eq
        simp only [Spend.TxRead.body_inputs] at eq
        rw [eq]
        exact h.valid
      cache := (t.engine 88 8 (by decide) (by decide) (by decide) (by decide)).trans h.cache
      cached := t.cached h.cached }

/-- The signature check of the script in slot `cur.index` of the list has its
inputs. -/
theorem Signs.given (h : Signs p H I vm flags ctx m) (f : GoFrame p H a g I m m)
    (own : GoOwned p H a I vm 440 m) (at_ : q.vm = vm) (sep : cur.sep = 0)
    (fields : readLE m (vm + 128) 8 = cur.table ∧ readLE m (vm + 136) 8 = word cur.count ∧
      readLE m (vm + 152) 8 = word cur.index ∧ readLE m (vm + 168) 8 = 0 ∧
      readLE m (vm + 392) 8 = 0 ∧ readLE m (vm + 424) 8 = 0)
    (place : Source p H a m cur.record 24)
    (header : RV64.NewEngine.SliceAt m cur.record cur.text (word script.length) (word cur.cap))
    (text : Span p.readable cur.text script.length ∧ Span I cur.text script.length ∧
      Stored cur.text script m)
    (fits : cur.Fits script) (small : script.length < 2 ^ 31) (parses : Spend.Parses script)
    (keyAt : Slice (Of p I vm) m q.key (word key.length) q.keyCap key)
    (sigAt : Slice (Of p I vm) m q.sig (word sig.length) q.sigCap sig)
    (short : key.length ≤ 520 ∧ sig.length ≤ 520) :
    OpCheckSig.Given p H a m q cur flags script sig key ctx.index := by
  subst at_
  have engine (off n : Nat) (fits : off + n ≤ 440) : Source p H a m (q.vm + word off) n :=
    .owned (part_owned own off n fits)
  have first := engine 0 4 (by decide)
  rw [show q.vm + word 0 = q.vm from BitVec.add_zero q.vm] at first
  have reads (x : Word) (mem : Of p I q.vm x) : Reads p H a m x := by
    rcases mem.2 with input | inner
    · exact ⟨mem.1, f.safe x input, f.off x input⟩
    exact ⟨mem.1, of_span (own.safe.field 8 64 (by decide)) inner,
      of_span (own.off.field 8 64 (by decide)) inner⟩
  exact
    { keyAt := { keyAt with span := keyAt.span.mono reads }
      sigAt := { sigAt with span := sigAt.span.mono reads }
      flagsAt := ⟨first, h.mask⟩
      short := short
      scriptAt :=
        { fields := engine 128 48 (by decide)
          table := ⟨fields.1, by simpa [BitVec.add_assoc] using fields.2.1⟩
          place := ⟨by simpa [BitVec.add_assoc] using fields.2.2.1, by
            simpa [BitVec.add_assoc, sep, word] using fields.2.2.2.1⟩
          span := place
          slice := ⟨by simpa using header.1, header.2.1, header.2.2⟩
          bytes := ⟨.input f text.1 text.2.1, text.2.2⟩ }
      fits := fits
      small := small
      parses := by rw [sep]; exact parses
      legacy := ⟨engine 392 8 (by decide), fields.2.2.2.2.1⟩
      untapped := ⟨engine 424 8 (by decide), fields.2.2.2.2.2⟩
      tx := h.tx.mono reads
      sized := h.sized
      indexAt := ⟨engine 72 8 (by decide), h.indexAt⟩
      valid := h.valid
      cache := ⟨engine 88 8 (by decide), h.cache⟩
      cached := h.cached }

end BtcLean.Impl.ISA.X86.PayToHash
