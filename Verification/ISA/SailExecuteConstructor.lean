import SailExecuteExtension

/-!
  # Pairing the RV64 NewEngine client with Sail

  Each allocation separates two traces of client instructions.
  The response comes from the same runtime as the checked constructor.
  Its preservation of live bytes restores the image invariant for
  the next segment.

  Checked claims:
  * Both newobject calls and both makeslice calls are reached in order.
  * Every client instruction through the return retires in Sail.
    The four runtime responses are explicit, external transitions.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open NewEngine (Returned StackSetup ObjectCall StackCall Allocated withObject roots)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old vm pair main alt script cap ptr : Word} {respond : State → Option State}
  {s call back : State} {bytes : List UInt8} {n i : Nat} {ra : Word} {tokens : List Script.Token}

private def LiveText (live : Word → Prop) : Prop :=
  ∀ a code, ExecuteImages a code → Span live a code.size

private theorem initialText
    (start : ExecuteStart p live respond old vm pair main alt m r script cap bytes s)
    (support : StackSetup p live old m) : Loaded p ExecuteImages m := by
  intro a code mem
  obtain ⟨ex, image, cert⟩ := execute_loaded start.env (execute_stacks support)
    start.parser start.images start.opcode start.dispatch
    (heap := m) (fun _ _ _ _ => rfl) a code mem
  exact ⟨⟨ex.1, ex.2.mono (execute_within p).1⟩, image, cert⟩

/-- The client reaches a specific allocation in Sail. Its external
response supplies the same fresh region at the original link. -/
def PairedAllocation (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old ptr : Word) (n : Nat) (request : State → Prop) (s back : State) : Prop :=
  ∃ call, Relation.ReflTransGen (PairedIn p ExecuteImages) s call ∧
    request call ∧ respond call = some back ∧ Next.Resumes live call back ∧
    back.regs 10 = ptr ∧ Allocated p live old ptr n

private theorem allocation {keep : Word → Prop} (ramOK : UserRAM p)
    (text : LiveText live) (sub : ∀ x, live x → keep x)
    (loaded : Loaded p ExecuteImages s.mem)
    (trace : CheckedTrace (executeOnly p) s call) (even : call.pc.toNat % 2 = 0)
    {request : State → Prop} (req : request call)
    (reply : respond call = some back) (regs : Next.Resumes keep call back)
    (result : back.regs 10 = ptr) (fresh : Allocated (executeOnly p) keep old ptr n) :
    PairedAllocation p keep respond old ptr n request s back ∧
      Loaded p ExecuteImages back.mem := by
  refine ⟨⟨call, paired_segment ramOK execute_gap loaded trace even,
    req, reply, regs, result, fresh⟩, ?_⟩
  intro a code mem
  obtain ⟨ex, mapped, cert⟩ := loaded.after trace a code mem
  exact ⟨ex, regs.2.2.2.mapped ((text a code mem).mono sub) mapped, cert⟩

/-- NewEngine reaches two object and two slice requests in order.
Sail matches the five client segments, including the return to the
caller. The responder supplies exactly the four allocation results. -/
def PairedConstructor (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old vm pair main alt : Word) (m : Memory) (r : Nat → Word) (s : State) : Prop :=
  ∃ engine scripts data other,
    PairedAllocation p live respond old vm 440
      (ObjectCall (executeOnly p) old (r 27) (btcdRV64NewEngineBase + 226)
        btcdRV64EngineTypeBase btcdRV64EngineType 440)
      ⟨btcdRV64NewEngineBase, r, m⟩ engine ∧
    PairedAllocation p (withObject live vm 440) respond old pair 48
      (ObjectCall (executeOnly p) old (r 27) (btcdRV64NewEngineBase + 682)
        btcdRV64ScriptPairTypeBase btcdRV64ScriptPairType 48)
      engine scripts ∧
    PairedAllocation p (roots live vm pair) respond old main (24 * 1003)
      (StackCall (executeOnly p) old (r 27) (btcdRV64NewEngineBase + 1096) 1003)
      scripts data ∧
    PairedAllocation p (withObject (roots live vm pair) main (24 * 1003)) respond old alt
      (24 * 1000)
      (StackCall (executeOnly p) old (r 27) (btcdRV64NewEngineBase + 1160) 1000)
      data other ∧
    PairedReturnIn p ExecuteImages other (· = s)

/-- The four client calls and the final return retire in Sail for
any represented scriptSig length. The responder keeps all linked
images live across each allocation. -/
theorem paired_newEngine {len : Word}
    (ret : Returned (executeOnly p) live respond old vm pair main alt r m script len cap s)
    (ramOK : UserRAM p)
    (text : ∀ a code, ExecuteImages a code → Span live a code.size)
    (loaded : Loaded p ExecuteImages m) :
    PairedConstructor p live respond old vm pair main alt m r s := by
  obtain ⟨before, ⟨_, _, ⟨_, first, second⟩, third, fourth⟩, ret, last, _⟩ := ret
  obtain ⟨_, engine, a, req₁, reply₁, regs₁, ptr₁, fresh₁, b⟩ := first
  obtain ⟨_, scripts, c, req₂, reply₂, regs₂, ptr₂, fresh₂, d⟩ := second
  obtain ⟨_, data, e, req₃, reply₃, regs₃, ptr₃, fresh₃, f⟩ := third
  obtain ⟨_, other, g, req₄, reply₄, regs₄, ptr₄, fresh₄, h⟩ := fourth
  obtain ⟨engineRun, code₁⟩ := allocation ramOK text (fun _ hx => hx)
    loaded a (by rw [req₁.1]; decide) req₁ reply₁ regs₁ ptr₁ fresh₁
  obtain ⟨pairRun, code₂⟩ := allocation ramOK text (fun _ hx => .inl hx)
    code₁ (b.trans c) (by rw [req₂.1]; decide) req₂ reply₂ regs₂ ptr₂ fresh₂
  obtain ⟨mainRun, code₃⟩ := allocation ramOK text (fun _ hx => .inl (.inl hx))
    code₂ (d.trans e) (by rw [req₃.1]; decide) req₃ reply₃ regs₃ ptr₃ fresh₃
  obtain ⟨altRun, code₄⟩ := allocation ramOK text (fun _ hx => .inl (.inl (.inl hx)))
    code₃ (f.trans g) (by rw [req₄.1]; decide) req₄ reply₄ regs₄ ptr₄ fresh₄
  exact ⟨engine, scripts, data, other, engineRun, pairRun, mainRun, altRun,
    paired_end ramOK execute_gap code₄ ⟨before, s, h, ret, last, rfl⟩⟩

/-- The same checked engine state that supplies Execute is reached
by the paired constructor, using the original loaded stack helpers. -/
theorem ExecuteStart.constructor
    (start : ExecuteStart p live respond old vm pair main alt m r script cap bytes s)
    (ramOK : UserRAM p) (support : StackSetup p live old m) :
    PairedConstructor p live respond old vm pair main alt m r s := by
  have text : LiveText live := execute_safe start.env (execute_stacks support)
    start.parser start.images start.opcode start.dispatch (fun _ _ keep _ => keep)
  exact paired_newEngine start.ret ramOK text (initialText start support)

/-- The paired constructor returns the engine used by the paired push
loop. The check under the original permissions holds for that same
state. Execute stops before the last stack-depth check. -/
theorem paired_constructorPushSequence (ramOK : UserRAM p) (seq : Spend.PushSequence bytes tokens)
    (size : bytes.length ≤ 10000) (nonempty : 0 < bytes.length)
    (depth : tokens.length ≤ 1000)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i n 0)
    (entry : Execute.PushSequenceEntry p live respond m r old ra e bytes tokens.length) :
    ∃ vm pair main alt s t,
      NewEngine.Returned p live respond old vm pair main alt r m e.script 0 e.cap s ∧
      PairedConstructor p live respond old vm pair main alt m r s ∧
      PairedPush p live m r old vm main ra bytes tokens s t := by
  obtain ⟨env, clean, pushOnly, minimal, witness, stack, runtime, apart, free, image, first,
    second, length, support, allocations, src, even, images, code, dispatch, table, _, _, _,
    calls⟩ := entry
  obtain ⟨vm, pair, main, alt, s, start⟩ := execute_start seq size nonempty e env clean
    pushOnly minimal witness stack runtime apart free image first second length support
    allocations src even images code dispatch table (by
      intro vm pair main alt s ret
      obtain ⟨frame, array, _⟩ := calls vm pair main alt s ret
      exact ⟨frame, array⟩)
  obtain ⟨t, result⟩ := start.paired ramOK seq nonempty size depth ra
  exact ⟨vm, pair, main, alt, s, t, execute_returned start.ret,
    start.constructor ramOK support, result⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_newEngine
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecuteStart.constructor
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_constructorPushSequence

end BtcLean.Impl.ISA.RV64.SailCheck
