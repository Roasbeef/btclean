import BtcLean.Impl.ISA.RV64.MethodStack
import BtcLean.Impl.ISA.RV64.NumberPop
import BtcLean.Impl.ISA.RV64.PushNumber
import BtcLean.Impl.ISA.ScriptStackEngine

/-!
  # Numbers in the functions of the stack opcodes on RV64

  OP_PICK and OP_ROLL pop a number, and OP_SIZE pushes one. The proofs of PopInt
  and PushInt are about the main stack of the engine.

  Checked claims:
  * After PopInt the function goes on with the number and the other items, or
    with an error.
  * After PushInt the encoding of the number is on top of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Handler (Ground Items)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (readNumber)

variable {G : Ground} {lib : Library} {L : Layout} {rs : List (Word × Nat)} {a : StackArea}
  {sp ret : Word} {depth d top cost : Nat} {first m m' heap : Memory} {l : Fields} {xs : List Item}
  {u : State} {post : State → Prop}

/-- The items of a function on the main stack of the engine. -/
abbrev OnMain (G : Ground) (L : Layout) (rs : List (Word × Nat)) (sp : Word) (depth : Nat)
    (first : Memory) (l : Fields) (cost : Nat) (xs : List Item) (m : Memory) : Prop :=
  StackStage G.p G.H L rs sp G.g depth G.I G.start first (G.vm + 288) G.main G.rows l cost xs m

/-- The address of the number of the items. -/
theorem count_at (vm : Word) : vm + 288 + 8 = vm + 296 := by bv_decide

/-- The facts about the engine for a callee. -/
theorem StackStage.ground (b : OnMain G L rs sp depth first l cost xs m) (e : Handler.Stage G a m')
    (deep : d ≤ depth) (fits : top ≤ L.top) : Handler.Stage G ⟨sp, d, top⟩ m := by
  have count := b.owned.count
  rw [count_at] at count
  have all : Handler.Stage G ⟨sp, depth, L.top⟩ m :=
    { e with frame := b.stage.kept.frame, depth := count, rows := b.owned.array }
  exact all.enter deep fits

/-- The items on the main stack of the engine. -/
theorem StackStage.items (b : OnMain G L rs sp depth first l cost xs m)
    (seen : ∀ x ∈ xs, x.At G.p G.I m) : Items G xs m :=
  b.holds.stacked (count_at _).symm seen

/-- The function calls PopInt and continues in both cases. -/
theorem StackStage.popInt (b : OnMain G L rs sp depth first l cost xs m)
    (e : Handler.Stage G a m') (seen : ∀ x ∈ xs, x.At G.p G.I m)
    (at_ : Enters btcdRV64StackPopIntBase ret sp G.g m u) (code : PopCode G lib)
    (even : ret &&& ~~~1 = ret) (deep : 184 ≤ depth) (object : u.regs 10 = G.vm + 288)
    (few : xs.length ≤ G.rows) (room : cost + G.H.charge 24 ≤ G.H.room first)
    (avoid : Avoid l [(8, 8)] L.top) (fits : 16 ≤ L.frame) (high : 48 ≤ L.top)
    (good : ∀ t x ys n, xs = x :: ys → readNumber x.bytes = .ok n → Runs ret sp G.g t →
      t.regs 10 = BitVec.ofInt 64 n → t.regs 11 = 0 →
      OnMain G L rs sp depth first l (cost + G.H.charge 24) ys t.mem → Served G.p lib post t)
    (bad : ∀ t, (∀ x ys n, xs = x :: ys → readNumber x.bytes ≠ .ok n) → Runs ret sp G.g t →
      t.regs 11 ≠ 0 →
      Stage G.p G.H L rs sp G.g depth G.I G.start first l (cost + G.H.charge 24) t.mem →
      Served G.p lib post t) :
    Served G.p lib post u := by
  have ground := b.ground e (d := depth) (top := 48) le_rfl high
  refine RV64.popInt code (d := depth) ⟨at_.run.pc, by rw [at_.link]; exact even, at_.run.thread, by
    rw [at_.run.stack, at_.mem]; exact ground⟩ deep (by rw [at_.mem]; exact b.items seen) few object
    (by have := b.stage.effect.grown.room; rw [at_.mem]; omega) fun t back spent popped => ?_
  have run := at_.back back
  have count := b.owned.count
  rw [count_at] at count
  have next := b.stage.visit (qs := [(G.vm + 296, 8)]) (n := 8) at_
    (spent.mono fun q mem => ⟨q, List.mem_reverse.mp mem, .refl q⟩)
    (fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, b.mine _ (.head _), 0, by simpa using (count_at G.vm).symm, le_rfl⟩)
    (fun q mem => by obtain rfl := List.mem_singleton.mp mem; exact count) avoid fits
  have grown := spent.grown
  rw [at_.mem] at grown
  have owned := b.owned.after grown
  cases xs with
  | nil => exact bad t (fun _ _ _ eq => by cases eq) run popped next
  | cons x ys =>
  unfold Popped at popped
  dsimp only at popped
  cases eq : readNumber x.bytes with
  | error e =>
    rw [eq] at popped
    exact bad t (fun x' ys' n eq' => by cases eq'; rw [eq]; nofun) run popped next
  | ok n =>
  rw [eq] at popped
  obtain ⟨value, nil, items⟩ := popped
  have stage : Handler.Stage G ⟨sp, depth, L.top⟩ t.mem := by
    have := owned.count
    rw [count_at] at this
    exact { e with frame := next.kept.frame, depth := this, rows := owned.array }
  exact good t x ys n rfl eq run value nil ⟨next, owned, stage.holds items, b.mine⟩

/-- The function calls PushInt and continues. The function keeps no words in the
argument slots of its callee. -/
theorem StackStage.pushInt {n : Int} (b : OnMain G L rs sp depth first l cost xs m)
    (e : Handler.Stage G a m') (seen : ∀ x ∈ xs, x.At G.p G.I m)
    (at_ : Enters btcdRV64PushIntBase ret sp G.g m u) (code : PushCode G lib)
    (even : ret &&& ~~~1 = ret) (deep : 120 ≤ depth) (object : u.regs 10 = G.vm + 288)
    (number : u.regs 11 = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 63)
    (few : xs.length < G.rows) (room : cost + G.H.charge 9 ≤ G.H.room first)
    (avoid : Avoid l [(8, 16)] L.top) (fits : 24 ≤ L.frame) (high : 48 ≤ L.top)
    (next : ∀ t, Runs ret sp G.g t →
      Handler.Pushed G xs (BtcLean.Script.ScriptNum.encode n) first t.mem →
      Stage G.p G.H L rs sp G.g depth G.I G.start first l (cost + G.H.charge 9) t.mem →
      Served G.p lib post t) :
    Served G.p lib post u := by
  have ground := b.ground e (d := depth) (top := 48) le_rfl high
  refine RV64.pushInt code (d := depth) ⟨at_.run.pc, by rw [at_.link]; exact even,
    at_.run.thread, by rw [at_.run.stack, at_.mem]; exact ground⟩ deep
    (by rw [at_.mem]; exact b.items seen) few object number small
    (by have := b.stage.effect.grown.room; rw [at_.mem]; omega) fun t back spent pushed => ?_
  rw [at_.mem] at pushed
  refine next t (at_.back back) (pushed.before b.stage.effect.grown) ?_
  refine b.stage.visit (qs := ranges (G.vm + 288) G.main G.rows) (n := 16) at_
    (spent.mono fun q mem => ⟨q, ?_, .refl q⟩) (fun q mem => ⟨q, b.mine q mem, .refl q⟩)
    (fun q mem => ?_) avoid fits
  · rw [ranges, count_at]
    simp only [Handler.spots, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem ⊢
    tauto
  simp only [ranges, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact b.owned.count
  exact b.owned.array

end BtcLean.Impl.ISA.RV64.Method
