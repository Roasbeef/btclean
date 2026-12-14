import BtcLean.Impl.ISA.RV64.EvalPayloadFullResume

/-!
  # A checked RV64 push at full capacity

  After the reader returns a nonempty data token, the full-stack
  branch calls the growth helper. The new vector retains the previous
  headers, appends the copied data and holds twice as many slots.
  The next depth test is shared with the spare-capacity branch.

  Checked claims:
  * The checked dispatch and helper return reach the depth test with
    the old payloads protected and the old header allocation released.
  * The caller retains the original reader, cursor and register state.
  * The 1001st push reaches the excess-depth path.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (beforeMove bothArrays afterMove)
open Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias base fn sp guard canary old array buf ptr a : Word} {m heap out : Memory}
  {s t u v : State} {r regs rs : Nat → Word} {d n k cap : Nat} {bytes : List UInt8}
  {op : UInt8} {token : Script.Token} {tail rest : List UInt8}

/-- The insertion trace includes dispatch from the reader return,
the linked call, all runtime responses and the depth computation. -/
def Full.Via (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn old array buf ptr : Word) (d n : Nat) (s t : State) : Prop :=
  ∃ regs back,
    CheckedTrace p s ⟨base + -0x4b752, regs, s.mem⟩ ∧
    Full.Called base s.regs regs old d ∧
    Full.Calls p live response base fn (s.regs 2) old array buf ptr d n
      ⟨base + -0x4b752, regs, s.mem⟩ back ∧
    CheckedTrace p back t

/-- The whole path leaves each live executable image mapped. -/
theorem Full.Via.mapped {code : Array (BitVec 8)}
    (run : Full.Via p live response base fn old array buf ptr d n s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨_, _, _, _, calls, tail⟩ := run
  exact tail.mapped (calls.mapped image ex span) ex.2
/-- A successful read with a full stack and MINIMALDATA off reaches
the combined depth test. The helper allocates a doubled array, copies
the current token, relocates the previous items and releases the old
array. Any remaining script stays unread. -/
theorem fullPush
    (env : Full.Layout p live m (bias + coreRV64EvalScriptBase) guard canary
      r old buf d cap token.data)
    (ok : r 10 = 1) (version : r 22 = 0) (active : r 24 = -1)
    (opcode : readLE m (r 2 + 204) 4 = word token.opcode.toNat)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (runtime : Full.Runtime p live response bias fn old buf d token.data.length r m) :
    let base := bias + coreRV64EvalScriptBase
    ∃ array ptr t,
      Full.Via p live response base fn old array buf ptr d token.data.length
        ⟨base + 400, r, m⟩ t ∧
      Heap.Fresh (beforeMove live old d) p.readable p.writable 0 0 array (48 * d) ∧
      Heap.Fresh (bothArrays live old array d) p.readable p.writable 0 0 ptr token.data.length ∧
      Span (fun x => ¬afterMove live array ptr d token.data.length x) old (24 * d) ∧
      Spare.Ready base d r t.mem t ∧
      Full.Result live r old array buf ptr d cap token.data m t.mem := by
  obtain ⟨regs, path, site⟩ := env.dispatch ok version active opcode parse pos bound
  obtain ⟨array, ptr, t, calls, block, fresh, free, grown⟩ :=
    env.insert path site pos bound runtime
  obtain ⟨u, tail, ready, result⟩ := env.resume site calls grown
  exact ⟨array, ptr, u, ⟨regs, t, path, site, calls, tail⟩, block, fresh, free, ready, result⟩

/-- The same checked depth test follows the growth and in-place
branches. It preserves the new stack and reaches the cursor test
up to item 1000 or the overflow path at item 1001. -/
theorem fullLimit (env : Full.Layout p live m base guard canary r old buf d cap bytes)
    (path : Full.Via p live response base fn old array buf ptr d bytes.length
      ⟨base + 400, r, m⟩ t)
    (site : Spare.Ready base d r t.mem t)
    (result : Full.Result live r old array buf ptr d cap bytes m t.mem) :
    ∃ u, CheckedTrace p t u ∧ u.pc = (if d = 1000 then base + 5608 else base + 508) ∧
      Held r u.regs ∧ u.regs 24 = -1 ∧ u.mem = t.mem ∧
      Full.Result live r old array buf ptr d cap bytes m u.mem := by
  have image := path.mapped env.image env.exec env.code
  obtain ⟨u, trace, pc, held, active, same⟩ := site.check env.growth.depth.2 image env.exec
  exact ⟨u, trace, pc, held, active, same, same.symm ▸ result⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
