import BtcLean.Impl.ISA.RV64.EvalDiscard

/-!
  # Interpreter return for a first push above the element limit

  The reader decodes a complete first token and obtains its buffer.
  No assumption is made about the remaining opcodes or the payload's
  truth value.

  Checked claims:
  * The first allocation and the reached release use the same pointer
    and the exact length of the parsed payload.
  * The interpreter returns false with optional status five.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory} {response : State → Option State}
  {sp bias guard canary data stop : Word} {r : Nat → Word}
  {token : Script.Token} {op : UInt8} {tail rest : List UInt8}

/-- A reader allocation followed by an error cleanup, without a stack allocation. -/
def Discarded (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp buf : Word) (n : Nat) (s back : State) : Prop :=
  ∃ t, Allocated p live response base sp buf n s t ∧
    ViaDelete p (remaining live sp) response base sp buf n t back

/-- From interpreter entry an oversized first token gives a finite
false return through the reader call, size test and buffer release. -/
theorem returns_oversize
    (prog : Program p m (bias + coreRV64EvalScriptBase) sp guard canary r data stop (op :: tail))
    (env : Inputs p live m (bias + coreRV64EvalScriptBase) sp guard data (op :: tail).length)
    (code : Span live (bias + coreRV64EvalScriptBase) coreRV64EvalScript.size)
    (cell : Span live (bias + coreRV64EvalScriptBase + 0x6bba48#64) 8)
    (status : r 16 ≠ 0 → Span live (r 16) 4 ∧ DisjointRead (sp + -112) 112 (r 16) 4)
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000)
    (parse : Script.Token.read op tail = some (token, rest)) (large : 520 < token.data.length)
    (runtime : Runtime p live response (bias + coreRV64EvalScriptBase) sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩)
    (release : Discard p live response (bias + coreRV64EvalScriptBase) sp token.data.length
      ⟨bias + coreRV64EvalScriptBase, r, m⟩) :
    ∃ buf back, Discarded p live response (bias + coreRV64EvalScriptBase) sp buf token.data.length
        ⟨bias + coreRV64EvalScriptBase, r, m⟩ back ∧
      Returns p back (Rejected live sp r m) := by
  obtain ⟨buf, s, alloc, ready⟩ := first prog env readable small parse (by omega) runtime
  obtain ⟨back, path, ret⟩ :=
    discard env prog.ready.text code prog.reader.write cell prog.reader.cell.2.2
      prog.reader.key.2.1 status (deleteAt bias) alloc ready large release
  exact ⟨buf, back, ⟨s, alloc, path⟩, ret⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
