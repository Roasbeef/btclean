import BtcLean.Impl.ISA.RV64.EvalCopyNext

/-!
  # Retaining the unread script and the reader vector across a stack copy

  Checked claims:
  * Protected fields outside the helper, interpreter and stack header
    have the values they had at interpreter entry.
  * The original prevector still identifies the script end. Dropping
    the parsed token gives exactly the unread suffix in memory.
  * The original reader vector retains its header and payload.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap mem out : Memory}
  {base sp guard canary data stop a buf : Word} {r : Nat → Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token} {n : Nat}

/-- External reads after the first stack copy reflect just the
initial interpreter writes outside the stack object and both frames. -/
def CopiedReads (live : Word → Prop) (r : Nat → Word) (sp : Word) (m out : Memory) : Prop :=
  ∀ a n, Span live a n → DisjointRead (sp + -112) 112 a n → DisjointRead sp 1744 a n →
    DisjointRead (r 10) 24 a n → readLE out a n = readLE (pending r m) a n

/-- The reader and copy preserve all the caller's protected external reads. -/
theorem copiedReads (frame : AfterRead r m heap sp) (read : Kept live sp heap mem)
    (copy : Eval.Copy.Kept live sp (r 10) mem out) : CopiedReads live r sp m out := by
  intro x k span low high stack
  exact (copy _ _ span low stack).trans ((read.external span low high).trans (frame _ _ low high))

/-- Any field of an untouched live region retains its initial bytes. -/
theorem CopiedReads.field (h : CopiedReads live r sp m out)
    (span : Span live a n) (low : DisjointRead (sp + -112) 112 a n)
    (safe : Numeric.SeparateData r sp a n) (stack : DisjointRead (r 10) 24 a n)
    (i k : Nat) (fits : i + k ≤ n) :
    readLE out (a + word i) k = readLE m (a + word i) k :=
  (h _ _ (span.field i k fits) (low.field i k fits) (safe.1.field i k fits)
    (stack.field i k fits)).trans (pending_read _ (safe.2.field i k fits))

/-- The script header still gives the same end pointer and the cursor
after a successful token points at exactly the original suffix bytes. -/
theorem CopiedReads.suffix (h : CopiedReads live r sp m out)
    (prog : Program p m base sp guard canary r data stop (op :: tail))
    (object : Span live (r 11) 32) (low : DisjointRead (sp + -112) 112 (r 11) 32)
    (stack : DisjointRead (r 10) 24 (r 11) 32)
    (script : Span live data (op :: tail).length)
    (away : DisjointRead (r 10) 24 data (op :: tail).length)
    (parse : Script.Token.read op tail = some (token, rest)) :
    EndAt out (r 11) stop ∧ ScriptRange out (data + word token.byteSize) stop rest := by
  have same := h.field object low prog.object stack
  have ptr : readLE out (r 11) 8 = readLE m (r 11) 8 := by
    simpa [word] using same 0 8 (by decide)
  have storage : Storage out (r 11) data (op :: tail).length := by
    unfold Storage
    erw [ptr, same 28 4 (by decide)]
    exact prog.storage
  have view : ScriptRange out data stop (op :: tail) := by
    apply prog.view.after
    intro i hi
    have eq := h.field script prog.reader.script.1 prog.script away i 1 (by omega)
    rw [readByte, readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  obtain ⟨_, _, suffix, size⟩ := Script.Token.read_consumes parse
  refine ⟨storage.endAt view, ?_⟩
  rw [suffix]
  exact view.drop (by omega)

/-- After the copy the original reader vector still owns its payload.
No byte in the reader allocation aliases either written region. -/
theorem readerIntact (env : Eval.Copy.Inputs p live m r base sp guard canary)
    (child : Span live (sp + -112) 112)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf bytes.length)
    (vec : Output.Holds mem (sp + 312) buf (buf + word bytes.length) bytes)
    (copy : Eval.Copy.Kept (withBuffer live buf bytes.length) sp (r 10) mem out) :
    Output.Holds out (sp + 312) buf (buf + word bytes.length) bytes := by
  have old : Eval.Copy.Kept live sp (r 10) mem out :=
    fun x k span => copy x k (span.mono fun _ h => .inl h)
  have slot := Eval.Copy.slot old env.reserved
  refine ⟨vec.1.after ?_, ?_⟩
  · intro i hi
    rw [BitVec.add_assoc]
    apply slot
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (312 + i % 2 ^ 64) % 2 ^ 64 + 8 ≤ 1744
    omega
  · intro i hi
    have fits : i + 1 ≤ bytes.length := by omega
    have eq := copy _ _ ((bufferLive reader).field i 1 fits)
      ((reader.apart child).flip.field i 1 fits)
      ((reader.apart env.copy.stackVec.1).flip.field i 1 fits)
    rw [readByte, readByte] at eq
    apply Eq.trans _ (vec.2 i hi)
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.Eval.Payload
