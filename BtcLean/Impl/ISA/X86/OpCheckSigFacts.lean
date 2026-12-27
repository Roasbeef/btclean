import BtcLean.Impl.ISA.X86.BaseVerifyGiven
import BtcLean.Impl.ISA.X86.SigCacheKeys
import BtcLean.Impl.ISA.X86.ScriptAt
import BtcLean.Impl.ISA.X86.VerifierBlocks

/-!
  # The inputs of btcd's CHECKSIG opcode on x86-64

  After the two pops the opcode reads the key, the signature, the current
  script, the flags and the transaction. All of them lie outside its frame. The
  signature cache of the engine is one that `C` allows, nil by default, and the
  engine has no Taproot context.

  Checked claims:
  * The steps of the opcode keep its inputs, and its callees may read them.
  * The inputs give those of the verifier constructor and of the verify method.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Holds)
open BtcLean.Impl.ISA.Spend (flagWord)
open BtcLean.Impl.ISA.Spend.TxRead (count Spans Sized)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args Inputs ScriptAt)

/-- The facts about the engine, the key and the signature that hold during the
whole opcode. The signature cache of the engine is one that `C` allows. -/
structure Facts (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (q : Args)
    (cur : Cursor) (flags : Script.Flags) (script sig key : List UInt8) (index : Nat)
    (C : Word → Prop := (· = 0)) : Prop where
  /-- The public key. -/
  keyAt : Slice (Reads p H a m) m q.key (word key.length) q.keyCap key
  /-- The signature with its hash type. -/
  sigAt : Slice (Reads p H a m) m q.sig (word sig.length) q.sigCap sig
  /-- The script flags are the first word of the engine. -/
  flagsAt : Source p H a m q.vm 4 ∧ readLE m q.vm 4 = flagWord flags
  /-- Both slices are script elements. -/
  short : key.length ≤ 520 ∧ sig.length ≤ 520
  /-- The current script. -/
  scriptAt : ScriptAt p H a m q.vm cur script
  /-- Its limits. -/
  fits : cur.Fits script
  /-- The length of a script is in the range of the byte routines. -/
  small : script.length < 2 ^ 31
  /-- Every opcode of the script code can be read. -/
  parses : Spend.Parses (script.drop cur.sep)
  /-- There is no Taproot context. -/
  untapped : Source p H a m (q.vm + 424) 8 ∧ readLE m (q.vm + 424) 8 = 0
  /-- The transaction in the engine. -/
  tx : Spans (Reads p H a m) m (q.vm + 8)
  /-- It is not too large. -/
  sized : Sized m (q.vm + 8)
  /-- The index in the engine. -/
  indexAt : Source p H a m (q.vm + 72) 8 ∧ readLE m (q.vm + 72) 8 = word index
  /-- The signed input exists. -/
  valid : index < count m (q.vm + 8 + 8)
  /-- The signature cache of the engine is one that `C` allows. -/
  cache : Source p H a m (q.vm + 88) 8 ∧ C (readLE m (q.vm + 88) 8)
  /-- The type assertion of the hash call has its cached answer. -/
  cached : writerAssert.Cached p H m

variable {p : Permissions} {H : GoHeap} {a : StackArea} {m start heap : Memory} {q : Args}
  {sp g ptr : Word} {cur : Cursor} {flags : Script.Flags} {script sig key : List UInt8}
  {method : UInt8} {index depth cost : Nat} {I : Word → Prop} {L : Layout} {l : Segwit.Fields}
  {C : Word → Prop}

/-- The inputs of the opcode are inputs below its frame. -/
theorem Facts.within {k d top : Nat} (h : Facts p H a m q cur flags script sig key index C)
    (f : GoFrame p H a g I start m) (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    Facts p H (a.callee k d top) m q cur flags script sig key index C :=
  have reads {x : Word} (r : Reads p H a m x) : Reads p H (a.callee k d top) m x :=
    r.callee f.held deep fits
  { h with
    keyAt := { h.keyAt with span := h.keyAt.span.mono fun _ => reads }
    sigAt := { h.sigAt with span := h.sigAt.span.mono fun _ => reads }
    flagsAt := ⟨h.flagsAt.1.callee f.held deep fits, h.flagsAt.2⟩
    scriptAt := h.scriptAt.within f deep fits
    untapped := ⟨h.untapped.1.callee f.held deep fits, h.untapped.2⟩
    tx := h.tx.mono fun _ => reads
    indexAt := ⟨h.indexAt.1.callee f.held deep fits, h.indexAt.2⟩
    cache := ⟨h.cache.1.callee f.held deep fits, h.cache.2⟩ }

/-- The steps of the opcode keep its inputs. -/
theorem Facts.after (h : Facts p H ⟨sp, depth, L.top⟩ m q cur flags script sig key index C)
    (k : Kept p H L sp g depth I start m l cost heap) :
    Facts p H ⟨sp, depth, L.top⟩ heap q cur flags script sig key index C := by
  have slice {src len cap : Word} {bytes : List UInt8}
      (h : Slice (Reads p H ⟨sp, depth, L.top⟩ m) m src len cap bytes) :
      Slice (Reads p H ⟨sp, depth, L.top⟩ heap) heap src len cap bytes :=
    { h with
      span := (k.source (Reads.source h.span)).reads
      bytes := fun i hi => (k.same (Reads.source h.span) i hi).trans (h.bytes i hi) }
  have value {a x : Word} {n : Nat}
      (h : Source p H ⟨sp, depth, L.top⟩ m a n ∧ readLE m a n = x) :
      Source p H ⟨sp, depth, L.top⟩ heap a n ∧ readLE heap a n = x := by
    have same := k.load h.1 0 n (by omega)
    rw [BitVec.add_zero] at same
    exact ⟨k.source h.1, same.trans h.2⟩
  have same : ∀ x, Reads p H ⟨sp, depth, L.top⟩ m x → heap x = m x := fun _ => k.byte
  exact { h with
    keyAt := slice h.keyAt
    sigAt := slice h.sigAt
    flagsAt := value h.flagsAt
    scriptAt := h.scriptAt.after k
    untapped := value h.untapped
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
    cached := k.effect.cached h.cached }

/-- The inputs of the verifier constructor. -/
theorem Facts.inputs (h : Facts p H a m q cur flags script sig key index C)
    (filled : 0 < sig.length) : Inputs p H a m q flags sig key :=
  ⟨h.keyAt, h.sigAt, h.flagsAt, h.short, filled⟩

/-- The inputs of the verify method, for a filled record at `ptr` and a key that
parses. -/
theorem Facts.verify (h : Facts p H a m q cur flags script sig key index C)
    (filled : 0 < sig.length) (keyed : Spend.keyParses key = true)
    (source : Source p H a m ptr 112)
    (holds : Holds m ptr
      ((SigParse.Verifier.made q cur).fields (script.drop cur.sep) sig key method)) :
    BaseVerify.Given p H a m ptr (SigParse.Verifier.made q cur) (script.drop cur.sep) sig key
      method index C where
  source := source
  holds := holds
  script := h.scriptAt.code h.fits
  bound := by
    have := h.small
    have := h.fits.room
    have := h.fits.cut
    rw [List.length_drop]
    exact ⟨by omega, show _ ≤ cur.cap - cur.sep by omega, show cur.cap - cur.sep < _ by omega⟩
  parses := h.parses
  signature := ⟨Reads.source h.sigAt.span, h.sigAt.bytes⟩
  derAt := (h.inputs filled).derAt
  keyAt := h.keyAt
  short := ⟨h.short.2, h.short.1⟩
  tx := h.tx
  sized := h.sized
  indexAt := h.indexAt
  valid := h.valid
  cache := h.cache
  parsed := fun _ => Spend.keyParses_length keyed
  cached := h.cached

end BtcLean.Impl.ISA.X86.OpCheckSig
