import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceStore

/-!
  # A checked RV64 token read in the push loop

  Checked claims:
  * The existing vector reader either reuses its buffer or grows and releases it.
  * Both routes return the decoded opcode, updated cursor and exact payload.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- The reader is called from the loop and returns through its linked
instruction. The trace distinguishes reuse from replacement. -/
def Read (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf : Word) (cap : Nat) (dest : Word) (n : Nat) (s t : State) : Prop :=
  ∃ call, CheckedTrace p s call ∧ ReaderCall base s.regs s.mem call ∧
    SecondPath p live response base sp buf cap dest n call t

/-- A read preserves each mapped image covered by the live set. -/
theorem Read.mapped {code : Array (BitVec 8)}
    (path : Read p live response base sp buf cap dest n s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨_, run, _, read⟩ := path
  exact read.mapped (run.mapped image ex.2) ex span

/-- An allocator is required only if the current token exceeds the
reader capacity and the call has actually been reached. -/
def ReaderHeap (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf : Word) (cap n : Nat) (s : State) : Prop :=
  cap < n → ∀ call, CheckedTrace p s call → ReaderCall base s.regs s.mem call →
    GetOp.Allocator response live p.readable p.writable (base + 0xa50a) (sp + -112) buf cap call

/-- The linked reader returns the current bytes in an allocation of
capacity equal to the larger of its prior capacity and the new length. -/
theorem readToken {call : State}
    (args : ReaderCall base regs heap call) (top : regs 2 = sp) (endReg : regs 27 = stop)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (even : base.toNat % 2 = 0)
    (reader : Reader p heap base sp guard cursor (op :: tail).length)
    (view : ScriptRange heap cursor stop (op :: tail))
    (cur : readLE heap (sp + 208) 8 = cursor)
    (script : DisjointRead sp 1744 cursor (op :: tail).length)
    (safe : DisjointRead sp 1744 guard 8) (span : Span p.readable cursor (op :: tail).length)
    (env : Inputs p live heap base sp guard cursor (op :: tail).length)
    (fresh : Heap.Fresh live p.readable p.writable 0 0 buf cap)
    (head : Output.Header heap (sp + 312) buf a (buf + word cap))
    (runtime : cap < token.data.length → GetOp.Allocator response live p.readable p.writable
      (base + 0xa50a) (sp + -112) buf cap call)
    (parse : Script.Token.read op tail = some (token, rest)) :
    ∃ dest t, SecondPath p live response base sp buf cap dest token.data.length call t ∧
      t.pc = base + 400 ∧ GetOp.Restored call.regs t.regs ∧ Kept live sp heap t.mem ∧
      Output.Holds t.mem (sp + 312) dest (dest + word (max cap token.data.length)) token.data ∧
      t.regs 10 = 1 ∧ readLE t.mem (sp + 204) 4 = word token.opcode.toNat ∧
      readLE t.mem (sp + 208) 8 = cursor + word token.byteSize := by
  have payload : Output.payload (op :: tail) = token.data := by
    rw [Output.payload, Scan.read, parse]
  by_cases fits : token.data.length ≤ cap
  · obtain ⟨before, t, run, ret, step, pc, restore, keep, vec, result⟩ :=
      readAgain args top endReg access write aligned even reader view cur script safe span
        env.caller env.child env.script env.key fresh head (by rw [payload]; exact fits)
    rw [ReadResult, Scan.read, parse] at result
    rw [payload] at vec
    refine ⟨buf, t, ?_, pc, restore, reusedFields fresh keep, ?_, result⟩
    · rw [SecondPath, ite_eq_left fits]
      exact ⟨rfl, fresh, before, run, ret, step⟩
    rwa [max_eq_left fits]
  have large := Nat.lt_of_not_le fits
  obtain ⟨dest, before, t, run, ret, step, pc, restore, keep, space, vec, result⟩ :=
    readLarger args top endReg access write aligned even reader view cur script safe span
      env fresh head (by rw [payload]; exact large) (runtime large)
  rw [ReadResult, Scan.read, parse] at result
  rw [payload] at run space vec
  refine ⟨dest, t, ?_, pc, restore, keptAfterRelease fresh keep, ?_, result⟩
  · rw [SecondPath, ite_eq_right fits]
    exact ⟨⟨before, run, ret, step⟩, space⟩
  rwa [max_eq_right large.le]

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
