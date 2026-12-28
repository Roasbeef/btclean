import BtcLean.Impl.ISA.RV64.Reflect.WideFetch
import BtcLean.Impl.ISA.RV64.Reflect.WideRun
import BtcLean.Impl.ISA.RV64.Tape.PlanFits
import BtcLean.Impl.ISA.RV64.Tape.Step
import BtcLean.Impl.ISA.Tape.Call
import BtcLean.Impl.ISA.Tape.Merge

/-!
  # Symbolic runs of RV64 functions with 64-bit arithmetic

  A run follows calls by their contracts. At a branch that depends on a word it follows both ways
  to the point where they meet. The program counter zero stands for the return address.

  Checked claims:
  * A successful symbolic run describes the machine run.
  * `branch_leads`: a single branch after such a run, such as the end of a loop.
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.Btcd.RiscV (Word State Instruction execute)
open BtcLean.Impl.ISA.Reflect (Shape Layout Result nth forceNat forceNat_eq)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.Tape
open Wide (Frozen)

/-- The address after a jump to the contents of a register. -/
def leave (c : Content) (v : Word) : Option Nat := match c with
  | .addr 0 off => forceNat ((off + v.toNat) % 0x10000000000000000) fun target =>
    match (target % 2).beq 0 && !target.beq 0 with
    | true => some target
    | false => none
  | .addr 1 0 => match v.toNat.beq 0 with
    | true => some 0
    | false => none
  | _ => none

/-- Go on at an address that is not zero. -/
def goto (pc : Nat) (s : View) (k : View → Result (Log × View)) : Result (Log × View) :=
  forceNat pc fun pc => match pc.beq 0 with
    | true => .fail 41
    | false => k ⟨pc, s.regs, s.slots⟩

/-- Jump to the contents of a register. -/
def jump (t : Log) (d : Nat) (width : Nat) (c : Content) (v : Word) (s : View) :
    Result (Log × View) := match leave c v with
  | some pc =>
    let next := s.put width d (.addr 0 (s.pc + width))
    .ok (t, ⟨pc, next.regs, next.slots⟩)
  | none => .fail 44

/-- The registers after a call. -/
def renew (c : Callee) (reg : Nat → Content) (res : Content) : List Content :=
  (List.range 32).map fun i => match c.kept.contains i with
    | true => reg i
    | false => match c.result with
      | some j => match i.beq j with
        | true => res
        | false => .top
      | none => .top

/-- Call the first function at this address whose arguments fit. -/
def callAny (shapes : List Shape) (t : Log) (s : View) : List Callee → Result (Log × View)
  | [] => .fail 45
  | c :: rest => match c.entry.beq s.pc with
    | false => callAny shapes t s rest
    | true => match leave (s.reg 1) 0 with
      | none => .fail 46
      | some pc => match c.call shapes t s.reg s.slots with
        | .ok (t, slots, res) => Slot.forceParts (renew c s.reg res) fun regs =>
            .ok (t, ⟨pc, regs, slots⟩)
        | _ => callAny shapes t s rest

/-- The point where the two ways after a branch meet. -/
def meeting (pc : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (a, b) :: rest => match a.beq pc with
    | true => some b
    | false => meeting pc rest

/-- Choose between the states after the two ways. -/
def View.merge (t : Log) (i : Nat) (a b : View) : Result (Log × View) :=
  match a.pc.beq b.pc with
  | true => Log.next (zip (Content.merge · i) t a.regs b.regs) fun t regs =>
      Slot.forceParts regs fun regs => Log.next (a.slots.merge t i b.slots) fun t slots =>
        .ok (t, ⟨a.pc, regs, slots⟩)
  | false => .fail 47

/-- The address of an object is not zero. -/
def firm (shapes : List Shape) (reg : Nat → Content) (e : Recipe) (c : Content) : Content :=
  match c with
  | .top => match e with
    | .op .equal (.reg a) (.reg 0) => match locate shapes (reg a) 0 1 false with
      | .ok _ => .addr 0 0
      | _ => .top
    | _ => .top
  | c => c

/-- Run to the address `stop`. -/
def advance (G : Plan) : Nat → Nat → Log → View → Result (Log × View)
  | 0, _, _, _ => .fail 48
  | n + 1, stop, t, s => match s.pc.beq stop with
    | true => .ok (t, s)
    | false => match s.pc.beq 0 || !(s.pc % 2).beq 0 with
      | true => .fail 49
      | false => match G.code.fetch s.pc with
        | some (op, width) => match branch op with
          | some (e, sense, v) => Log.next (e.eval t s.reg) fun t c =>
            match firm G.shapes s.reg e c with
            | .addr 0 k => match (k % 0x10000000000000000).beq 0 with
              | true => match sense with
                | true => goto (s.pc + width) s (advance G n stop t)
                | false => goto ((s.pc + v.toNat) % 0x10000000000000000) s (advance G n stop t)
              | false => match sense with
                | true => goto ((s.pc + v.toNat) % 0x10000000000000000) s (advance G n stop t)
                | false => goto (s.pc + width) s (advance G n stop t)
            | .word i => match meeting s.pc G.joins with
              | some j =>
                (goto ((s.pc + v.toNat) % 0x10000000000000000) s (advance G n j t)).bind fun a =>
                (goto (s.pc + width) s (advance G n j a.1)).bind fun b =>
                (match sense with
                  | true => View.merge b.1 i a.2 b.2
                  | false => View.merge b.1 i b.2 a.2).bind fun r => advance G n stop r.1 r.2
              | none => .fail 50
            | _ => .fail 51
          | none => match op with
            | .jalr d a v => (jump t d width (s.reg a) v s).bind fun r => advance G n stop r.1 r.2
            | op => (step t G.shapes op width s).bind fun r =>
              goto r.2.pc r.2 (advance G n stop r.1)
        | none => match G.code.fetchExtra s.pc with
          | some (op, width) => (stepExtra t op width s).bind fun r =>
              goto r.2.pc r.2 (advance G n stop r.1)
          | none => (callAny G.shapes t s G.callees).bind fun r => advance G n stop r.1 r.2

/-- The address for a program counter. Zero stands for the return address. -/
def spot (W : World) : Nat → Word
  | 0 => W.base 1
  | n + 1 => BitVec.ofNat 64 (n + 1)

/-- The machine is at the program counter of the description, or it has returned. -/
structure View.Arrives (W : World) (t : Log) (shapes : List Shape) (u : State) (s : View) :
    Prop where
  /-- The program counters agree. -/
  pc : u.pc = spot W s.pc
  /-- Every register fits. -/
  regs : ∀ i, (s.reg i).Holds W t (Btcd.RiscV.reg u.regs i)
  /-- Every memory range fits. -/
  slots : s.slots.Holds W t shapes u.mem

variable {G : Plan} {W : World} {t t' : Log} {p : Permissions} {lib : Library} {s s' : View}
  {code : Btcd.RiscV.Memory → Prop} {u : State} {n stop pc i : Nat} {c : Content} {v x z : Word}
  {shapes : List Shape}

private theorem spot_pos (h : pc ≠ 0) : spot W pc = BitVec.ofNat 64 pc := by
  cases pc with
  | zero => contradiction
  | succ n => rfl

theorem View.Arrives.holds (h : s.Arrives W t shapes u) (pos : s.pc ≠ 0) :
    s.Holds W t shapes u := ⟨h.pc.trans (spot_pos pos), h.regs, h.slots⟩

private theorem firm_holds {e : Recipe} (layout : Layout W.place p shapes) (null : ¬p.readable 0)
    (held : s.Holds W t shapes u) (h : c.Holds W t (e.value (Btcd.RiscV.reg u.regs))) :
    (firm shapes s.reg e c).Holds W t (e.value (Btcd.RiscV.reg u.regs)) := by
  unfold firm
  split
  · split
    · rename_i a
      split
      · rename_i q found
        obtain ⟨base, off, s', valid, at_⟩ := locate_valid (held.regs a) found
        have span := (layout.fits _ _ valid.range).readable.2 q.offset
          (by have := valid.bound; omega)
        rw [← at_, show Btcd.RiscV.reg u.regs a + 0 = Btcd.RiscV.reg u.regs a from
          BitVec.add_zero _] at span
        have ne : (Btcd.RiscV.reg u.regs a == Btcd.RiscV.reg u.regs 0) = false := by
          rw [beq_eq_false_iff_ne]
          intro eq
          rw [eq] at span
          exact null span
        change bit (Btcd.RiscV.reg u.regs a == Btcd.RiscV.reg u.regs 0) = _
        rw [ne]
        exact (show (0 : Word) = W.base 0 + 0 by rw [W.origin]; rfl)
      · trivial
    · trivial
  · exact h

theorem goto_ok {k : View → Result (Log × View)} {r : Log × View} (h : goto pc s k = .ok r) :
    pc ≠ 0 ∧ k ⟨pc, s.regs, s.slots⟩ = .ok r := by
  unfold goto at h
  rw [forceNat_eq] at h
  split at h
  · contradiction
  · rename_i pos
    exact ⟨fun zero => by rw [zero] at pos; contradiction, h⟩

private theorem even_word {x : Word} (even : x.toNat % 2 = 0) : x &&& ~~~1 = x := by
  have : x &&& 1 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    simpa using even
  bv_decide

/-- The address after a jump. -/
theorem leave_holds (h : leave c v = some pc) (held : c.Holds W t x)
    (even : (W.base 1).toNat % 2 = 0) : x + v = spot W pc ∧ (x + v).toNat % 2 = 0 := by
  unfold leave at h
  split at h
  · rename_i off
    rw [forceNat_eq] at h
    split at h
    · rename_i whole
      cases h
      rw [Bool.and_eq_true, Bool.not_eq_true'] at whole
      have two := Nat.eq_of_beq_eq_true whole.1
      have sum : x + v = BitVec.ofNat 64 ((off + v.toNat) % 0x10000000000000000) := by
        rw [Content.Holds, W.origin] at held
        rw [held]
        apply BitVec.eq_of_toNat_eq
        simp
      rw [spot_pos fun zero => by rw [zero] at whole; exact absurd whole.2 (by decide)]
      refine ⟨sum, ?_⟩
      rw [sum, BitVec.toNat_ofNat]
      omega
    · contradiction
  · split at h
    · rename_i zero
      cases h
      have zero : v = 0 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true zero)
      have same : x + v = W.base 1 := by
        rw [Content.Holds] at held
        rw [held, zero]
        simp
      exact ⟨same, same ▸ even⟩
    · contradiction
  · contradiction

private theorem link (held : s.Holds W t shapes u) (width : Nat) :
    (Content.addr 0 (s.pc + width)).Holds W t (u.pc + BitVec.ofNat 64 width) := by
  rw [held.pc, ← BitVec.ofNat_add]
  exact Content.const_holds _

/-- A jump to the contents of a register. -/
theorem jump_holds {d a width : Nat} (held : s.Holds W t shapes u)
    (even : (W.base 1).toNat % 2 = 0) (h : jump t d width (s.reg a) v s = .ok (t', s')) :
    t' = t ∧ s'.Arrives W t shapes (execute (.jalr d a v) width u) := by
  unfold jump at h
  split at h
  · rename_i pc eq
    cases h
    obtain ⟨at_, two⟩ := leave_holds eq (held.regs a) even
    have next := View.put_holds held (link held width) width d
    refine ⟨rfl, ?_, next.regs, next.slots⟩
    change (Btcd.RiscV.reg u.regs a + v) &&& ~~~1 = _
    rw [even_word two, at_]
  · contradiction

theorem callAny_grows : ∀ {l : List Callee}, callAny shapes t s l = .ok (t', s') → t.Grows t'
  | [], h => by contradiction
  | c :: rest, h => by
    unfold callAny at h
    split at h
    · exact callAny_grows h
    · split at h
      · contradiction
      · split at h
        · rename_i called
          rw [Slot.forceParts_eq] at h
          cases h
          exact Callee.call_grows called
        · exact callAny_grows h

private theorem renew_holds {d : Callee} {res : Content} {r r' : Nat → Word}
    (regs : ∀ i, (s.reg i).Holds W t (Btcd.RiscV.reg r i))
    (kept : ∀ i ∈ d.kept, Btcd.RiscV.reg r' i = Btcd.RiscV.reg r i)
    (result : ∀ i, d.result = some i → res.Holds W t (Btcd.RiscV.reg r' i)) (pc i : Nat)
    (slots : Slots) :
    ((⟨pc, renew d s.reg res, slots⟩ : View).reg i).Holds W t (Btcd.RiscV.reg r' i) := by
  cases i with
  | zero => exact Content.const_holds 0
  | succ i =>
    change (nth .top (i + 1) (renew d s.reg res)).Holds W t _
    have get : ∀ (l : List Content) (j : Nat), nth .top j l = (l[j]?).getD .top := by
      intro l
      induction l with
      | nil => intro j; cases j <;> rfl
      | cons a l ih =>
        intro j
        cases j with
        | zero => rfl
        | succ j => exact ih j
    rw [get, renew, List.getElem?_map]
    by_cases lt : i + 1 < 32
    · rw [List.getElem?_range lt]
      change (match d.kept.contains (i + 1) with | true => _ | false => _ : Content).Holds W t _
      split
      · rename_i mem
        rw [kept _ (List.contains_iff_mem.mp mem)]
        exact regs _
      · split
        · rename_i j eq
          split
          · rename_i same
            exact result _ (Nat.eq_of_beq_eq_true same ▸ eq)
          · trivial
        · trivial
    · rw [List.getElem?_eq_none (by simpa using Nat.not_lt.mp lt)]
      trivial

/-- A call of a function. -/
theorem callAny_holds (fits : G.Fits W p lib code) (sound : t.Sound W.inputs)
    (held : s.Holds W t G.shapes u) (loaded : code u.mem) :
    ∀ {l : List Callee}, (∀ c ∈ l, c ∈ G.callees) →
      callAny G.shapes t s l = .ok (t', s') → Wide.Leads p lib u fun v =>
        s'.Arrives W t' G.shapes v ∧ Frozen p u.mem v.mem
  | [], _, h => by contradiction
  | c :: rest, sub, h => by
    unfold callAny at h
    have others := callAny_holds fits sound held loaded (l := rest) fun c mem =>
      sub c (.tail _ mem)
    split at h
    · exact others h
    · rename_i here
      split at h
      · contradiction
      · rename_i pc eq
        split at h
        · rename_i t1 slots res called
          rw [Slot.forceParts_eq] at h
          cases h
          obtain ⟨at_, two⟩ := leave_holds eq (held.regs 1) fits.even
          change Btcd.RiscV.reg u.regs 1 + BitVec.ofNat 64 0 = _ at at_
          rw [show Btcd.RiscV.reg u.regs 1 + (0 : Word) = Btcd.RiscV.reg u.regs 1 from
            BitVec.add_zero _] at two
          rw [BitVec.add_zero] at at_
          obtain ⟨layout, same, done⟩ := Callee.call_holds (back := Btcd.RiscV.reg u.regs 1)
            fits.layout sound held.regs held.slots called
          refine (fits.serves c (sub c (.head _)) u ?_ two loaded same layout).mono
            fun v ⟨back, same, effect⟩ => ⟨⟨back.trans at_, ?_, (done _ _ effect).1⟩, same⟩
          · rw [held.pc, Nat.eq_of_beq_eq_true here]
          · intro i
            exact renew_holds (t := t') (fun i => (held.regs i).later
              (Callee.call_grows called).extends) effect.kept (done _ _ effect).2 pc i slots
        · exact others h

theorem View.merge_grows {a b : View} (h : View.merge t i a b = .ok (t', s')) : t.Grows t' := by
  unfold View.merge at h
  split at h
  · unfold Log.next at h
    dsimp only at h
    rw [Slot.forceParts_eq] at h
    cases h
    exact (zip_grows (fun _ _ _ => Content.merge_grows) _ _ _).trans Slots.merge_grows
  · contradiction

/-- The merged description fits the state after the way that the machine takes. -/
theorem View.merge_holds {a b : View} (known : Knows W t i z)
    (held : (side z a b).Arrives W t shapes u) (h : View.merge t i a b = .ok (t', s')) :
    s'.Arrives W t' shapes u := by
  unfold View.merge at h
  split at h
  · rename_i same
    have same := Nat.eq_of_beq_eq_true same
    unfold Log.next at h
    dsimp only at h
    rw [Slot.forceParts_eq] at h
    cases h
    have grown : t.Grows (zip (Content.merge · i) t a.regs b.regs).1 :=
      zip_grows (fun _ _ _ => Content.merge_grows) _ _ _
    refine ⟨?_, fun j => ?_, Slots.merge_holds (known.later grown) ?_⟩
    · have := held.pc
      unfold side at this
      split at this
      · rwa [← same] at this
      · exact this
    · cases j with
      | zero => exact Content.const_holds 0
      | succ j =>
        have old := held.regs (j + 1)
        refine Content.Holds.later (zip_holds (d := Content.top) (P := fun t w c => c.Holds W t w)
          (fun _ _ => trivial) (fun _ _ _ => Content.merge_grows)
          (fun _ _ _ _ more h => h.later more.extends) (fun _ _ _ _ => Content.merge_holds)
          a.regs b.regs t (j + 1) _ known ?_) Slots.merge_grows.extends
        unfold side at old ⊢
        split at old <;> exact old
    · have old := held.slots
      unfold side at old ⊢
      split at old <;> exact old.later grown.extends
  · contradiction

/-- What a successful run proves. -/
def Leads (G : Plan) (W : World) (p : Permissions) (lib : Library)
    (code : Btcd.RiscV.Memory → Prop) (t : Log) (s : View) (t' : Log) (s' : View) : Prop :=
  t.Grows t' ∧ ∀ u : State, t.Sound W.inputs → s.Arrives W t G.shapes u → code u.mem →
    Wide.Leads p lib u fun v => s'.Arrives W t' G.shapes v ∧ Frozen p u.mem v.mem

/-- Consecutive runs. -/
theorem Leads.trans {t1 : Log} {s1 : View} (fits : G.Fits W p lib code)
    (one : Leads G W p lib code t s t1 s1) (two : Leads G W p lib code t1 s1 t' s') :
    Leads G W p lib code t s t' s' :=
  ⟨one.1.trans two.1, fun u sound held loaded => (one.2 u sound held loaded).bind
    fun v ⟨mid, same⟩ => (two.2 v (one.1.sound sound) mid (fits.kept _ _ loaded same)).mono
      fun _ ⟨last, same'⟩ => ⟨last, same.trans same'⟩⟩

/-- The machine executes the instruction at the program counter. -/
theorem code_step {c : CodeNumeral} {op : Instruction} {width : Nat} (loaded : c.Loaded p u.mem)
    (at_ : u.pc = BitVec.ofNat 64 pc) (even : pc % 2 = 0) (dec : c.fetch pc = some (op, width))
    (allowed : Allowed p u.regs op) : Wide.Step p u (execute op width u) := by
  have align : u.pc.toNat % 2 = 0 := by
    rw [at_, BitVec.toNat_ofNat]
    omega
  have size : c.bytes.size = c.size := by simp [CodeNumeral.bytes]
  have span := loaded.executable
  rw [size] at span
  obtain ⟨fetched, low, high⟩ := CodeNumeral.fetch_holds loaded.mapped dec u.regs
  rw [← at_] at fetched
  have part := span.field (pc - c.base) width (by omega)
  rw [← BitVec.ofNat_add, show c.base + (pc - c.base) = pc by omega, ← at_] at part
  exact .inl ⟨align, op, width, fetched, part, allowed, rfl⟩

/-- A branch of the code goes one of its two ways. -/
theorem branch_leads {c : CodeNumeral} {op : Instruction} {width : Nat} {e : Recipe} {sense : Bool}
    (loaded : c.Loaded p u.mem) (at_ : u.pc = BitVec.ofNat 64 pc) (even : pc % 2 = 0)
    (dec : c.fetch pc = some (op, width)) (cond : branch op = some (e, sense, v)) :
    Wide.Leads p lib u (· = ⟨if (e.value (Btcd.RiscV.reg u.regs) == 0) = sense then
      u.pc + BitVec.ofNat 64 width else u.pc + v, u.regs, u.mem⟩) := by
  obtain ⟨allowed, run⟩ := branch_execute (p := p) (u := u) (width := width) cond
  have step := code_step loaded at_ even dec allowed
  rw [run] at step
  exact .step step (.done rfl)

private theorem fetched {op : Instruction} {width : Nat} (fits : G.Fits W p lib code)
    (held : s.Holds W t G.shapes u) (loaded : code u.mem) (even : s.pc % 2 = 0)
    (dec : G.code.fetch s.pc = some (op, width)) (allowed : Allowed p u.regs op) :
    Wide.Step p u (execute op width u) :=
  code_step (fits.loaded _ loaded) held.pc even dec allowed

private theorem fetchedExtra {op : Wide.Extra} {width : Nat} (fits : G.Fits W p lib code)
    (held : s.Holds W t G.shapes u) (loaded : code u.mem) (even : s.pc % 2 = 0)
    (dec : G.code.fetchExtra s.pc = some (op, width)) (allowed : Wide.Allowed p u.regs op) :
    Wide.Step p u (Wide.execute op width u) := by
  have align : u.pc.toNat % 2 = 0 := by
    rw [held.pc, BitVec.toNat_ofNat]
    omega
  have loaded := fits.loaded _ loaded
  have size : G.code.bytes.size = G.code.size := by simp [CodeNumeral.bytes]
  have span := loaded.executable
  rw [size] at span
  obtain ⟨fetched, low, high⟩ := CodeNumeral.fetchExtra_holds loaded.mapped dec u.regs
  rw [← held.pc] at fetched
  have part := span.field (s.pc - G.code.base) width (by omega)
  rw [← BitVec.ofNat_add, show G.code.base + (s.pc - G.code.base) = s.pc by omega,
    ← held.pc] at part
  exact .inr ⟨align, op, width, fetched, part, allowed, rfl⟩

/-- A successful run describes the machine run. -/
theorem advance_leads (fits : G.Fits W p lib code)
    (h : advance G n stop t s = .ok (t', s')) : Leads G W p lib code t s t' s' := by
  induction n generalizing stop t s t' s' with
  | zero => contradiction
  | succ n ih =>
    unfold advance at h
    split at h
    · cases h
      exact ⟨.refl, fun u _ held _ => .done ⟨held, .refl⟩⟩
    split at h
    · contradiction
    rename_i fine
    rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at fine
    have pos : s.pc ≠ 0 := Nat.ne_of_beq_eq_false fine.1
    have even := Nat.eq_of_beq_eq_true fine.2
    -- A step and the rest of the run.
    have one {t1 : Log} {s1 : View} (grown : t.Grows t1)
        (step : ∀ u : State, t.Sound W.inputs → s.Holds W t G.shapes u → code u.mem →
          ∃ v, Wide.Step p u v ∧ s1.Arrives W t1 G.shapes v) :
        Leads G W p lib code t s t1 s1 := by
      refine ⟨grown, fun u sound held loaded => ?_⟩
      obtain ⟨v, step, next⟩ := step u sound (held.holds pos) loaded
      exact .step step (.done ⟨next, fun _ => step.frame⟩)
    split at h
    · rename_i op width dec
      split at h
      · rename_i e sense v cond
        have grown := e.eval_grows (t := t) (s := s.reg)
        have gives (u : State) (sound : t.Sound W.inputs) (held : s.Holds W t G.shapes u) :=
          e.eval_gives sound held.regs
        unfold Log.next at h
        dsimp only at h
        generalize e.eval t s.reg = r at h grown gives
        obtain ⟨t1, c⟩ := r
        dsimp only at h grown gives
        have sure (u : State) (sound : t.Sound W.inputs) (held : s.Holds W t G.shapes u) :
            (firm G.shapes s.reg e c).Holds W t1 (e.value (Btcd.RiscV.reg u.regs)) :=
          firm_holds fits.layout fits.null ⟨held.pc, fun i => (held.regs i).later grown.extends,
            held.slots.later grown.extends⟩ (gives u sound held).holds
        generalize firm G.shapes s.reg e c = c at h sure
        -- The machine takes one of the two ways.
        have way (u : State) (held : s.Holds W t G.shapes u) (loaded : code u.mem) :
            Wide.Step p u ⟨if (e.value (Btcd.RiscV.reg u.regs) == 0) = sense then
              BitVec.ofNat 64 (s.pc + width) else
              BitVec.ofNat 64 ((s.pc + v.toNat) % 0x10000000000000000), u.regs, u.mem⟩ := by
          obtain ⟨allowed, run⟩ := branch_execute (p := p) (u := u) (width := width) cond
          have step := fetched fits held loaded even dec allowed
          rw [run] at step
          have near : u.pc + BitVec.ofNat 64 width = BitVec.ofNat 64 (s.pc + width) := by
            rw [held.pc, BitVec.ofNat_add]
          have far : u.pc + v = BitVec.ofNat 64 ((s.pc + v.toNat) % 0x10000000000000000) := by
            rw [held.pc]
            apply BitVec.eq_of_toNat_eq
            simp
          rwa [near, far] at step
        have there {u : State} (held : s.Holds W t G.shapes u) {pc : Nat} (pos : pc ≠ 0) :
            View.Arrives W t1 G.shapes ⟨BitVec.ofNat 64 pc, u.regs, u.mem⟩
              ⟨pc, s.regs, s.slots⟩ :=
          ⟨(spot_pos pos).symm, fun i => (held.regs i).later grown.extends,
            held.slots.later grown.extends⟩
        split at h
        · rename_i k
          -- The condition is a known number.
          have value (u : State) (sound : t.Sound W.inputs) (held : s.Holds W t G.shapes u) :
              (e.value (Btcd.RiscV.reg u.regs) == 0) =
                (k % 0x10000000000000000).beq 0 := by
            have := sure u sound held
            change _ = W.base 0 + _ at this
            rw [this, W.origin, Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, ← BitVec.toNat_inj]
            simp
          have near (same : (k % 0x10000000000000000).beq 0 = sense) (pos' : s.pc + width ≠ 0) :
              Leads G W p lib code t s t1 ⟨s.pc + width, s.regs, s.slots⟩ :=
            one grown fun u sound held loaded => by
              have step := way u held loaded
              rw [value u sound held, ite_eq_left same] at step
              exact ⟨_, step, there held pos'⟩
          have far (other : (k % 0x10000000000000000).beq 0 ≠ sense)
              (pos' : (s.pc + v.toNat) % 0x10000000000000000 ≠ 0) :
              Leads G W p lib code t s t1
                ⟨(s.pc + v.toNat) % 0x10000000000000000, s.regs, s.slots⟩ :=
            one grown fun u sound held loaded => by
              have step := way u held loaded
              rw [value u sound held, ite_eq_right other] at step
              exact ⟨_, step, there held pos'⟩
          split at h
          · rename_i zero
            split at h <;> obtain ⟨pos', h⟩ := goto_ok h
            · exact .trans fits (near zero pos') (ih h)
            · exact .trans fits (far (by rw [zero]; decide) pos') (ih h)
          · rename_i zero
            split at h <;> obtain ⟨pos', h⟩ := goto_ok h
            · exact .trans fits (far (by rw [zero]; decide) pos') (ih h)
            · exact .trans fits (near zero pos') (ih h)
        · rename_i i
          split at h
          · rename_i j _
            obtain ⟨⟨t2, a⟩, first, h⟩ := Result.of_bind h
            obtain ⟨⟨t3, b⟩, second, h⟩ := Result.of_bind h
            obtain ⟨⟨t4, m⟩, third, h⟩ := Result.of_bind h
            obtain ⟨pos1, first⟩ := goto_ok first
            obtain ⟨pos2, second⟩ := goto_ok second
            have first := ih first
            have second := ih second
            have merged : t3.Grows t4 := by
              split at third <;> exact View.merge_grows third
            refine .trans fits ⟨grown.trans (first.1.trans (second.1.trans merged)),
              fun u sound held loaded => ?_⟩ (ih h)
            have held := held.holds pos
            have step := way u held loaded
            have known : Knows W t3 i (e.value (Btcd.RiscV.reg u.regs)) :=
              Knows.later (Knows.later ⟨grown.sound sound, sure u sound held⟩ first.1)
                second.1
            split at step
            · rename_i same
              have start := there held pos2
              refine .step step ((second.2 _ ((grown.trans first.1).sound sound)
                ⟨start.pc, fun i => (start.regs i).later first.1.extends,
                  start.slots.later first.1.extends⟩ loaded).mono fun w ⟨last, same'⟩ =>
                    ⟨?_, same'⟩)
              split at third <;> refine View.merge_holds known ?_ third <;>
              · unfold side
                rw [same]
                exact last
            · rename_i other
              refine .step step ((first.2 _ (grown.sound sound) (there held pos1)
                loaded).mono fun w ⟨last, same'⟩ => ⟨?_, same'⟩)
              have last : a.Arrives W t3 G.shapes w := ⟨last.pc,
                fun i => (last.regs i).later second.1.extends, last.slots.later second.1.extends⟩
              split at third <;> refine View.merge_holds known ?_ third <;>
              · unfold side
                rw [Bool.eq_not_of_ne other]
                exact last
          · contradiction
        · contradiction
      · split at h
        · rename_i d a v _
          obtain ⟨⟨t1, s1⟩, first, h⟩ := Result.of_bind h
          refine .trans fits (one ?_ fun u sound held loaded => ?_) (ih h)
          · unfold jump at first
            split at first
            · cases first
              exact .refl
            · contradiction
          · obtain ⟨rfl, next⟩ := jump_holds held fits.even first
            exact ⟨_, fetched fits held loaded even dec trivial, next⟩
        · obtain ⟨⟨t1, s1⟩, first, h⟩ := Result.of_bind h
          obtain ⟨pos', h⟩ := goto_ok h
          refine .trans fits (one (step_grows first) fun u sound held loaded => ?_) (ih h)
          obtain ⟨allowed, next⟩ := step_holds fits.layout sound held first
          exact ⟨_, fetched fits held loaded even dec allowed,
            next.pc.trans (spot_pos pos').symm, next.regs, next.slots⟩
    · split at h
      · rename_i op width dec
        obtain ⟨⟨t1, s1⟩, first, h⟩ := Result.of_bind h
        obtain ⟨pos', h⟩ := goto_ok h
        refine .trans fits (one (stepExtra_grows first) fun u sound held loaded => ?_) (ih h)
        obtain ⟨allowed, next⟩ := stepExtra_holds (p := p) sound held first
        exact ⟨_, fetchedExtra fits held loaded even dec allowed,
          next.pc.trans (spot_pos pos').symm, next.regs, next.slots⟩
      · obtain ⟨⟨t1, s1⟩, first, h⟩ := Result.of_bind h
        refine .trans fits ⟨callAny_grows first, fun u sound held loaded => ?_⟩ (ih h)
        exact callAny_holds fits sound (held.holds pos) loaded (fun _ => id) first

end BtcLean.Impl.ISA.RV64.Tape
