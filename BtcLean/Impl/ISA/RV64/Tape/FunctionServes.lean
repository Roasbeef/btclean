import BtcLean.Impl.ISA.RV64.Tape.Function

/-!
  # A checked RV64 function computes its operations

  Checked claims:
  * If the check of a function succeeds, then each legal call returns the values of the
    operations. The function keeps the registers of its caller, and it writes to its results and
    its stack area alone.
  * `reaches`: the same for a run that ends at a given address.
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE reg DisjointRead)
open BtcLean.Impl.ISA.Reflect (Assignment Shape Place Layout Result nth forceNat_eq)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.Tape

variable {W : World} {t : Log} {p : Permissions} {m : Memory} {r : Nat → Word} {back : Word}
  {c : Callee} {i j n : Nat} {os : List Object} {o : Object}

private theorem nth_get {α : Type} (d : α) : ∀ {l : List α} {i : Nat} {a : α},
    l[i]? = some a → nth d i l = a
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => Option.some.inj h
  | _ :: rest, i + 1, _, h => nth_get d (l := rest) (i := i) h

private theorem nth_none {α : Type} (d : α) : ∀ {l : List α} {i : Nat},
    l[i]? = none → nth d i l = d
  | [], i, _ => by cases i <;> rfl
  | _ :: _, 0, h => by contradiction
  | _ :: rest, i + 1, h => nth_none d (l := rest) (i := i) h

private theorem position_get : ∀ {l : List Nat} {k : Nat}, position i l = some k → l[k]? = some i
  | [], _, h => by contradiction
  | j :: rest, k, h => by
    unfold position at h
    split at h
    · rename_i same
      cases h
      rw [Nat.eq_of_beq_eq_true same]
      rfl
    · split at h
      · rename_i k' eq
        cases h
        exact position_get (l := rest) eq
      · contradiction

private theorem gathered_length : (gathered (·.read) r m os).length = readWords os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [gathered, List.flatMap_cons, List.length_append, readWords]
    split <;> rename_i own <;> rw [own]
    · dsimp only
      rw [Object.wordsAt_length]
      exact congrArg _ ih
    · exact (Nat.zero_add _).trans ih

/-- An argument in memory. -/
private theorem objects_start {front after : List Word} (len : front.length = n)
    (at_ : os[i]? = some o) (lt : j < o.count) :
    nth .unknown j (nth [] i (startObjects n os)) = .unknown ∨
      ∃ k, nth .unknown j (nth [] i (startObjects n os)) = ⟨o.width j, [.word k]⟩ ∧
        (front ++ (gathered (·.read) r m os ++ after))[k]? =
          some (readLE m (o.address r + BitVec.ofNat 64 (8 * j)) (o.width j)) := by
  induction os generalizing n i front with
  | nil => contradiction
  | cons o' os ih =>
    rw [gathered, List.flatMap_cons, startObjects]
    cases i with
    | zero =>
      cases at_
      cases o.read
      · exact .inl (nth_get _ (List.getElem?_replicate_of_lt lt))
      · refine .inr ⟨n + j, nth_get _ (show (List.map _ _)[j]? = _ by simp [lt]), ?_⟩
        dsimp only
        rw [List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left,
          List.append_assoc, List.getElem?_append_left (by simpa using lt), Object.wordsAt_get lt]
    | succ i =>
      cases o'.read
      · exact ih len at_
      · dsimp only
        rw [List.append_assoc, ← List.append_assoc front]
        exact ih (n := n + o'.count) (by simp [len]) at_

private theorem world_pick {args : List Word} {F : Calls} {B : Nat → Word} {zero : B 0 = 0}
    {k size : Nat} {x : Word} (h : args[k]? = some x) :
    (Content.word k).Holds ⟨F, args.reverse, B, zero⟩ ⟨[], size⟩ x := by
  change pick args.reverse k = some x
  rwa [pick, List.reverse_reverse]

namespace Function

variable {f : Function} {C : Calls} {g : Nat → Word}

/-- The words and the base addresses of a call. -/
private def world (f : Function) (C : Calls) (g : Nat → Word) (back : Word) (r : Nat → Word)
    (m : Memory) : World :=
  ⟨C, (f.args r m).reverse, fun b => match Nat.blt b 35 with
    | true => f.base back r b
    | false => look g b, rfl⟩

private theorem base_near {b : Nat} (lt : b < 35) :
    (world f C g back r m).base b = f.base back r b := by
  change (match Nat.blt b 35 with | true => _ | false => _) = _
  rw [Nat.blt_eq.mpr lt]

private theorem base_far {b : Nat} (far : distant b = true) :
    (world f C g back r m).base b = look g b := by
  rw [distant, Bool.or_eq_true] at far
  rcases far with zero | le
  · rw [Nat.eq_of_beq_eq_true zero]
    rfl
  · change (match Nat.blt b 35 with | true => _ | false => _) = _
    rw [show Nat.blt b 35 = false from Bool.eq_false_iff.mpr fun lt => by
      have := Nat.blt_eq.mp lt
      have := Nat.ble_eq.mp le
      omega]

/-- The ranges of the function start at the same addresses. -/
private theorem start_near (near : Callee.near f.toCallee = true) {s : Shape}
    (mem : s ∈ f.shapes) :
    s.start (world f C g back r m).place = s.start (f.place back r) := by
  refine congrArg (· + _) (base_near (f := f) (C := C) (g := g) (m := m) ?_)
  rw [Callee.near, Bool.and_eq_true] at near
  rcases List.mem_cons.mp mem with rfl | mem
  · exact show 2 < 35 by decide
  · obtain ⟨o, one, rfl⟩ := List.mem_map.mp mem
    have := Nat.blt_eq.mp (List.all_eq_true.mp near.1 o one)
    change o.reg + 3 < 35
    omega

private theorem start_table {e : Pool} (fine : e.fine = true) :
    e.shape.start (world f C g back r m).place = e.address g := by
  rw [Pool.fine, Bool.and_eq_true] at fine
  exact congrArg (· + _) (base_far (f := f) (C := C) (g := g) (m := m) fine.1)

/-- The log at the first instruction. -/
private def first (f : Function) : Log := ⟨[], readWords f.objects + f.scalars.length⟩

private theorem first_sound : (first f).Sound (world f C g back r m).inputs := by
  change _ = (f.args r m).reverse.length
  rw [List.length_reverse, Callee.args, List.length_append, gathered_length, List.length_map]
  rfl

private theorem own_regs (link : r 1 = back) (zero : r 0 = 0) (lt : i < 32) :
    (ownReg f.toCallee i).Holds (world f C g back r m) (first f) (r i) := by
  unfold ownReg
  split
  · rw [zero]
    exact (BitVec.add_zero _).symm
  · rw [link]
    exact (BitVec.add_zero _).symm
  · split
    · rename_i sp
      rw [Nat.eq_of_beq_eq_true sp]
      exact (BitVec.sub_add_cancel _ _).symm
    · split
      · rename_i k eq
        refine world_pick ?_
        rw [Callee.args, List.getElem?_append_right (by rw [gathered_length]; omega),
          gathered_length, Nat.add_sub_cancel_left, List.getElem?_map, position_get eq]
        rfl
      · change _ = World.base _ _ + _
        rw [base_near (by omega)]
        exact (BitVec.add_zero _).symm

private theorem given_mem {v : Nat} : ∀ {l : List (Nat × Nat)}, given i l = some v → (i, v) ∈ l
  | [], h => by contradiction
  | e :: rest, h => by
    unfold given at h
    split at h
    · rename_i same
      cases h
      rw [Nat.eq_of_beq_eq_true same]
      exact .head _
    · exact .tail _ (given_mem h)

private theorem twin_same : ∀ {l : List (Nat × Nat)}, (∀ e ∈ l, r e.1 = r e.2) →
    r i = r (twin i l)
  | [], _ => rfl
  | e :: rest, h => by
    unfold twin
    split
    · rename_i same
      rw [Nat.eq_of_beq_eq_true same]
      exact h e (.head _)
    · exact twin_same fun e mem => h e (.tail _ mem)

private theorem twin_lt : ∀ {l : List (Nat × Nat)}, (∀ e ∈ l, e.2 < 32) → i < 32 →
    twin i l < 32
  | [], _, lt => lt
  | e :: rest, h, lt => by
    unfold twin
    split
    · exact h e (.head _)
    · exact twin_lt (fun e mem => h e (.tail _ mem)) lt

private theorem start_regs (link : r 1 = back) (zero : r 0 = 0)
    (near : Callee.near f.toCallee = true) (same : f.Same r) (lt : i < 32) :
    (startReg f.toCallee i).Holds (world f C g back r m) (first f) (r i) := by
  rw [twin_same (i := i) same.1]
  unfold startReg
  split
  · rename_i v found
    rw [same.2 _ (given_mem found)]
    exact Content.const_holds v
  refine own_regs link zero (twin_lt (fun e mem => ?_) lt)
  rw [Callee.near, Bool.and_eq_true] at near
  exact Nat.blt_eq.mp (List.all_eq_true.mp near.2 e mem)

/-- The slots at the first instruction. -/
private theorem start_slots {P : Program} (loaded : P.Loaded g m)
    (fine : f.pools.all Pool.fine = true) (near : Callee.near f.toCallee = true)
    (pools : ∀ e ∈ f.pools, e ∈ P.pools) (short : ∀ o ∈ f.objects, o.tail ≤ 8) :
    f.start.slots.Holds (world f C g back r m) (first f) f.plan.shapes m := by
  have length : (startObjects 0 f.objects).length = f.objects.length := by
    have (n : Nat) : ∀ os : List Object, (startObjects n os).length = os.length := by
      intro os
      induction os generalizing n with
      | nil => rfl
      | cons o os ih =>
        unfold startObjects
        split <;> rw [List.length_cons, ih, List.length_cons]
    exact this 0 _
  intro i s at_ j inside
  cases i with
  | zero =>
    cases at_
    have : nth .unknown j (List.replicate f.frame Slot.unknown) = .unknown :=
      nth_get _ (List.getElem?_replicate_of_lt (by
        change 8 * j < 8 * f.frame at inside
        omega))
    change (nth .unknown j (List.replicate f.frame Slot.unknown)).Holds _ _ _
    rw [this]
    exact Slots.unknown_holds
  | succ i =>
    change (f.objects.map Callee.shape ++ f.pools.map Pool.shape)[i]? = some s at at_
    change (nth .unknown j (nth [] i
      (startObjects 0 f.objects ++ f.pools.map Pool.slots))).Holds _ _ _
    rcases Nat.lt_or_ge i f.objects.length with lt | ge
    · rw [List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map] at at_
      obtain ⟨o, one, rfl⟩ := Option.map_eq_some_iff.mp at_
      have same : nth [] i (startObjects 0 f.objects ++ f.pools.map Pool.slots) =
          nth [] i (startObjects 0 f.objects) := by
        have here := List.getElem?_eq_getElem (l := startObjects 0 f.objects) (i := i)
          (by rwa [length])
        rw [nth_get _ here]
        exact nth_get _ (by rw [List.getElem?_append_left (by rwa [length]), here])
      rw [same]
      have small := short o (List.mem_of_getElem? one)
      have lt := Object.covers small inside
      rcases objects_start (front := []) (after := f.scalars.map r) (r := r) (m := m)
        (n := 0) rfl one
        lt with none_ | ⟨k, eq, found⟩
      · rw [none_]
        exact Slots.unknown_holds
      · rw [eq]
        refine Slot.first_holds (Object.width_pos lt) (Object.width_le small) ?_
        rw [Shape.read_view (Object.bound lt)]
        rw [start_near near (List.mem_cons_of_mem _ (List.mem_map_of_mem
          (List.mem_of_getElem? one)))]
        exact world_pick found
    · rw [List.getElem?_append_right (by rwa [List.length_map]), List.length_map,
        List.getElem?_map] at at_
      obtain ⟨e, one, rfl⟩ := Option.map_eq_some_iff.mp at_
      have same : nth [] i (startObjects 0 f.objects ++ f.pools.map Pool.slots) = e.slots :=
        nth_get _ (by rw [List.getElem?_append_right (by rwa [length]), length, List.getElem?_map,
          one, Option.map_some])
      rw [same]
      change 8 * j < 8 * e.row.length at inside
      have there := List.getElem?_eq_getElem (l := e.row) (i := j) (by omega)
      have slot : nth .unknown j e.slots = .whole e.row[j] :=
        nth_get _ (by rw [Pool.slots, List.getElem?_map, there, Option.map_some])
      rw [slot]
      refine Slot.whole_holds ?_
      have mem := List.mem_of_getElem? one
      have own := List.all_eq_true.mp fine e mem
      rw [Shape.read_view (by change 8 * j + 8 ≤ 8 * e.row.length; omega), start_table own,
        loaded.2 e (pools e mem) j _ there]
      rw [Pool.fine, Bool.and_eq_true] at own
      have known := List.all_eq_true.mp own.2 _ (List.getElem_mem (by omega : j < e.row.length))
      generalize e.row[j] = c at known
      cases c with
      | addr b off =>
        change _ = World.base _ _ + _
        rw [base_far known]
        rfl
      | _ => contradiction

/-- The bytes that the function may change. -/
private def own (f : Function) (A : Assignment) (x : Word) : Prop :=
  ∃ s ∈ f.shapes, s.writable = true ∧ (x - s.start A).toNat < s.size

private theorem layout {P : Program} (fine : P.Permitted g p)
    (pools : ∀ e ∈ f.pools, e ∈ P.pools) (tables : f.pools.all Pool.fine = true)
    (near : Callee.near f.toCallee = true) (h : Layout (f.place back r) p f.shapes) :
    Layout (world f C g back r m).place (p.limit (own f (world f C g back r m).place))
      f.plan.shapes := by
  have cases_ {i : Nat} {s : Shape} (at_ : f.plan.shapes[i]? = some s) :
      f.shapes[i]? = some s ∨ ∃ e ∈ f.pools, s = e.shape := by
    change (f.shapes ++ f.pools.map Pool.shape)[i]? = some s at at_
    rcases Nat.lt_or_ge i f.shapes.length with lt | ge
    · rw [List.getElem?_append_left lt] at at_
      exact .inl at_
    · rw [List.getElem?_append_right ge, List.getElem?_map] at at_
      obtain ⟨e, one, rfl⟩ := Option.map_eq_some_iff.mp at_
      exact .inr ⟨e, List.mem_of_getElem? one, rfl⟩
  have table {e : Pool} (mem : e ∈ f.pools) :
      e.shape.start (world f C g back r m).place = e.address g :=
    start_table (List.all_eq_true.mp tables e mem)
  have same {i : Nat} {s : Shape} (one : f.shapes[i]? = some s) :
      s.start (world f C g back r m).place = s.start (f.place back r) :=
    start_near near (List.mem_of_getElem? one)
  refine ⟨fun i s at_ => ?_, fun i j s u at_ at_' ne writes => ?_⟩
  · rcases cases_ at_ with one | ⟨e, mem, rfl⟩
    · have good := h.fits i s one
      have start := same one
      refine ⟨start ▸ good.readable, fun writes => ⟨start ▸ (good.writable writes).1, fun k lt =>
        ⟨start ▸ (good.writable writes).2 k lt, s, List.mem_of_getElem? one, writes, ?_⟩⟩,
        start ▸ good.aligned⟩
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) lt
    · have span := (fine.2 e (pools e mem)).1
      rw [← table mem] at span
      refine ⟨span.mono fun _ both => both.1, nofun, ?_⟩
      rw [table mem]
      exact (fine.2 e (pools e mem)).2
  · rcases cases_ at_ with one | ⟨e, mem, rfl⟩
    · rcases cases_ at_' with two | ⟨e, mem, rfl⟩
      · rw [same one, same two]
        exact h.apart i j s u one two ne writes
      · intro k lt
        by_contra! inside
        have span := (fine.2 e (pools e mem)).1.2 k lt
        rw [← table mem] at span
        have own := ((h.fits i s one).writable writes).2 _ inside
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← same one, BitVec.add_comm,
          BitVec.sub_add_cancel] at own
        exact span.2 own
    · contradiction

private theorem content_unique {a : Content} {v w : Word} (h : a.beq a = true)
    (one : a.Holds W t v) (two : a.Holds W t w) : v = w := by
  cases a with
  | top => contradiction
  | addr b off => exact one.trans two.symm
  | word i => exact Option.some.inj (one.symm.trans two)
  | low x => contradiction

/-- The places of the objects. -/
private theorem places {A B : Assignment} : ∀ {os : List Object} {front after : List Shape},
    (∀ o ∈ os, (Callee.shape o).start A = (Callee.shape o).start B) →
    List.Forall₂ (fun need q => ∃ s, Reached A (front ++ (os.map Callee.shape ++ after)) need
      (need.start B) q s) (os.map Callee.shape)
      ((List.range os.length).map fun k => ⟨k + front.length, 0⟩)
  | [], _, _, _ => .nil
  | o :: os, front, after, same => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map]
    refine .cons ⟨Callee.shape o, ?_,
      (same o (.head _)).symm.trans (BitVec.add_zero _).symm, Nat.le_of_eq (Nat.zero_add _),
      Nat.mod_self _, Nat.zero_mod _, id⟩ ?_
    · simp
    · have := places (A := A) (B := B) (os := os) (front := front ++ [Callee.shape o])
        (after := after) fun o mem => same o (.tail _ mem)
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_singleton] at this
      simp only [List.cons_append, Function.comp_def, Nat.succ_eq_add_one]
      simpa only [Nat.add_assoc, Nat.add_comm 1] using this

private theorem values_get {ws xs : List Word} {l : List Operand} {x : Word}
    (h : Operand.values ws l = some xs) (at_ : xs[j]? = some x) :
    ∃ a, l[j]? = some a ∧ a.value ws = some x := by
  induction l generalizing xs j with
  | nil =>
    cases h
    contradiction
  | cons a l ih =>
    unfold Operand.values at h
    split at h
    · rename_i y ys one two
      cases h
      cases j with
      | zero =>
        cases at_
        exact ⟨a, rfl, one⟩
      | succ j => exact ih two at_
    · contradiction

private theorem start_view (link : r 1 = back) (same : f.Same r) (zero : r 0 = 0 := by rfl)
    (near : Callee.near f.toCallee = true) :
    (f.start.reg i).Holds (world f C g back r m) (first f) (r i) := by
  cases i with
  | zero =>
    rw [zero]
    exact (BitVec.add_zero _).symm
  | succ i =>
    change (nth .top (i + 1) ((List.range 32).map (startReg f.toCallee))).Holds _ _ _
    rcases Nat.lt_or_ge (i + 1) 32 with lt | ge
    · rw [nth_get _ (show (List.map _ _)[i + 1]? = some (startReg f.toCallee (i + 1)) by simp [lt])]
      exact start_regs link zero near same lt
    · rw [nth_none _ (show (List.map _ _)[i + 1]? = none by simp [ge])]
      trivial

private theorem neat_zero {l : List Nat} {f : Nat → Nat} : ∀ {os : List Object},
    (∀ o ∈ os, o.tail ≤ 8) → neat os (l.map fun k => ⟨f k, 0⟩) = true := by
  induction l with
  | nil =>
    intro os _
    cases os <;> rfl
  | cons k l ih =>
    intro os short
    cases os with
    | nil => rfl
    | cons o os =>
      rw [List.map_cons, neat, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨Nat.ble_eq.mpr (short o (.head _)), rfl⟩, ih fun o mem => short o (.tail _ mem)⟩

private theorem results_words :
    gathered (·.read) r m f.results = gathered (·.written) r m f.objects := by
  rw [results, gathered, gathered, List.flatMap_map]
  rfl

/-- If the check of a function succeeds, then the function computes the operations. A called
function runs with fewer writable bytes. -/
theorem serves {P : Program} {lib : Library} {e : Extract} {fuel : Nat}
    (ok : f.check fuel e = true) (text : f.code ∈ P.texts) (pools : ∀ e ∈ f.pools, e ∈ P.pools)
    (calls : ∀ c ∈ f.callees, ∀ q, P.Permitted g q → (∀ x, q.writable x → p.writable x) →
      q.readable = p.readable → Serves q lib (P.Loaded g) c (C c.number))
    (fine : P.Permitted g p) : Serves p lib (P.Loaded g) f.toCallee (e.eval C) := by
  intro u at_ even loaded equal laid
  unfold check at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨pos, short⟩, tables⟩, near⟩, ok⟩ := ok
  have short (o : Object) (mem : o ∈ f.objects) : o.tail ≤ 8 :=
    Nat.ble_eq.mp (List.all_eq_true.mp short o mem)
  split at ok
  case h_2 => contradiction
  rename_i t s outs done
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ended, ops⟩, last⟩, kept⟩ := ok
  have ops := of_decide_eq_true ops
  have last := of_decide_eq_true last
  unfold run at done
  obtain ⟨⟨t1, s1⟩, ran, done⟩ := Result.of_bind done
  obtain ⟨⟨t2, xs⟩, taken, done⟩ := Result.of_bind done
  dsimp only at taken done
  let r := reg u.regs
  let back := r 1
  let W := world f C g back r u.mem
  let q := p.limit (own f W.place)
  have fineq : P.Permitted g q := fine.fewer (fun _ => id) (fun _ => Iff.rfl) fun _ => And.left
  have fits : f.plan.Fits W q lib (P.Loaded g) := {
    layout := layout fine pools tables near laid
    loaded := fun m loaded => Program.text loaded fineq text
    kept := fun m heap loaded same => loaded.frozen fineq same
    null := fine.1.1
    even := even
    serves := fun c mem => calls c mem q fineq (fun _ => And.left) rfl }
  have begin_ : f.start.Arrives W (first f) f.plan.shapes u := {
    pc := by
      change _ = spot W f.entry
      rw [at_]
      unfold spot
      split
      · rename_i zero
        rw [zero] at pos
        contradiction
      · rename_i n eq
        rw [eq]
    regs := fun i => start_view rfl equal rfl near
    slots := start_slots loaded tables near pools short }
  obtain ⟨grown, lead⟩ := advance_leads fits ran
  refine ((lead u first_sound begin_ loaded).mono fun v ⟨stop, same⟩ => ?_).unlimited
  have sound : t1.Sound W.inputs := grown.sound first_sound
  have more : t1.Grows t2 := grabAll_grows taken
  have parts : Parts W f.plan.shapes (f.place back r) (f.results.map Callee.shape)
      ((List.range f.objects.length).map fun k => ⟨k + 1, 0⟩) := by
    rw [results, List.map_map]
    exact places (os := f.objects) (front := [f.stack]) (after := f.pools.map Pool.shape)
      fun o mem => start_near near (.tail _ (List.mem_map_of_mem mem))
  have clean : neat f.results ((List.range f.objects.length).map fun k => ⟨k + 1, 0⟩) = true := by
    refine neat_zero fun o mem => ?_
    obtain ⟨o', mem', rfl⟩ := List.mem_map.mp mem
    exact short o' mem'
  have memory := grabAll_holds (r := r) sound stop.slots parts clean taken
  rw [results_words] at memory
  obtain ⟨rfl, rfl, values⟩ : t = t2 ∧ s = s1 ∧
      Operand.values (t.words C W.inputs) outs = some (f.outs r v.mem (reg v.regs)) := by
    rw [Callee.outs]
    split at done
    · rename_i i eq
      split at done
      · rename_i x found
        cases done
        refine ⟨rfl, rfl, ?_⟩
        rw [eq]
        refine values_append memory ?_
        have := Content.operand_value found ((stop.regs i).later more.extends)
        change Operand.values _ [x] = some [reg v.regs i]
        rw [Operand.values, Operand.values]
        rw [show x.value (t.words C W.inputs) = _ from this]
      · contradiction
    · rename_i eq
      cases done
      rw [eq]
      exact ⟨rfl, rfl, memory.trans (congrArg some (List.append_nil _).symm)⟩
  have small (x : Word) (no : ¬(p.writable x ∧ own f W.place x)) : v.mem x = u.mem x := same x no
  refine ⟨stop.pc.trans ?_, fun x no => small x fun both => no both.1, fun i mem => ?_,
    fun j x at_ => ?_, fun x away => small x fun ⟨_, s, mem, writes, inside⟩ => ?_⟩
  · rw [Nat.eq_of_beq_eq_true ended]
    rfl
  · have fine_ := List.all_eq_true.mp kept i mem
    rw [Bool.and_eq_true] at fine_
    have eq := Content.eq_of_beq fine_.1
    have old := start_regs (f := f) (C := C) (m := u.mem) (i := i) (g := g) rfl rfl near equal
      (Nat.blt_eq.mp fine_.2)
    exact content_unique (by rw [eq] at fine_; exact fine_.1) (eq ▸ stop.regs i)
      (old.later grown.extends)
  · obtain ⟨a, one, two⟩ := values_get values at_
    rw [Extract.eval, ← last, ← ops, one]
    exact (congrArg (·.getD 0) (show a.value _ = some x from two)).symm
  · refine absurd inside (Nat.not_lt.mpr ?_)
    rw [show s.start W.place = s.start (f.place 0 r) from
      (start_near near mem).trans (Callee.start_same mem back 0)]
    exact away s mem writes

/-- The values of the registers that `operands` collects. -/
private theorem operands_values {W : World} {t : Log} {s : View} {r : Nat → Word} :
    ∀ {gives : List Nat} {ys : List Operand}, operands s gives = some ys →
      (∀ i, (s.reg i).Holds W t (r i)) →
        Operand.values (t.words W.calls W.inputs) ys = some (gives.map r)
  | [], ys, h, _ => by
    cases h
    rfl
  | i :: rest, ys, h, held => by
    unfold operands at h
    split at h
    · rename_i a l one two
      cases h
      have value := Content.operand_value one (held i)
      have more := operands_values two held
      rw [Operand.values, value, more]
      rfl
    · contradiction

/-- If the check of a run to the address `stop` succeeds, then each legal state at the entry
reaches that address. The written objects and the registers `gives` have the values of the
operations. -/
theorem reaches {P : Program} {lib : Library} {e : Extract} {fuel stop : Nat} {gives : List Nat}
    (ok : f.checkTo fuel stop gives e = true) (text : f.code ∈ P.texts)
    (pools : ∀ e ∈ f.pools, e ∈ P.pools)
    (calls : ∀ c ∈ f.callees, ∀ q, P.Permitted g q → (∀ x, q.writable x → p.writable x) →
      q.readable = p.readable → Serves q lib (P.Loaded g) c (C c.number))
    (fine : P.Permitted g p) (u : State) (at_ : u.pc = BitVec.ofNat 64 f.entry)
    (even : (reg u.regs 1).toNat % 2 = 0) (loaded : P.Loaded g u.mem)
    (equal : f.Same (reg u.regs))
    (laid : Layout (f.place (reg u.regs 1) (reg u.regs)) p f.shapes) :
    Wide.Leads p lib u fun v => v.pc = BitVec.ofNat 64 stop ∧ Wide.Frozen p u.mem v.mem ∧
      (∀ i ∈ f.kept, reg v.regs i = reg u.regs i) ∧
      ∀ j x, (gathered (·.written) (reg u.regs) v.mem f.objects ++
          gives.map (reg v.regs))[j]? = some x → x = e.eval C (f.args (reg u.regs) u.mem) j := by
  unfold checkTo at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨pos, there⟩, short⟩, tables⟩, near⟩, ok⟩ := ok
  have short (o : Object) (mem : o ∈ f.objects) : o.tail ≤ 8 :=
    Nat.ble_eq.mp (List.all_eq_true.mp short o mem)
  split at ok
  case h_2 => contradiction
  rename_i t s outs done
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨ended, ops⟩, last⟩, kept⟩ := ok
  have ops := of_decide_eq_true ops
  have last := of_decide_eq_true last
  unfold runTo at done
  obtain ⟨⟨t1, s1⟩, ran, done⟩ := Result.of_bind done
  obtain ⟨⟨t2, xs⟩, taken, done⟩ := Result.of_bind done
  dsimp only at taken done
  let r := reg u.regs
  let back := r 1
  let W := world f C g back r u.mem
  let q := p.limit (own f W.place)
  have fineq : P.Permitted g q := fine.fewer (fun _ => id) (fun _ => Iff.rfl) fun _ => And.left
  have fits : f.plan.Fits W q lib (P.Loaded g) := {
    layout := layout fine pools tables near laid
    loaded := fun m loaded => Program.text loaded fineq text
    kept := fun m heap loaded same => loaded.frozen fineq same
    null := fine.1.1
    even := even
    serves := fun c mem => calls c mem q fineq (fun _ => And.left) rfl }
  have begin_ : f.start.Arrives W (first f) f.plan.shapes u := {
    pc := by
      change _ = spot W f.entry
      rw [at_]
      unfold spot
      split
      · rename_i zero
        rw [zero] at pos
        contradiction
      · rename_i n eq
        rw [eq]
    regs := fun i => start_view rfl equal rfl near
    slots := start_slots loaded tables near pools short }
  obtain ⟨grown, lead⟩ := advance_leads fits ran
  refine ((lead u first_sound begin_ loaded).mono fun v ⟨stop_, same⟩ => ?_).unlimited
  have sound : t1.Sound W.inputs := grown.sound first_sound
  have more : t1.Grows t2 := grabAll_grows taken
  have parts : Parts W f.plan.shapes (f.place back r) (f.results.map Callee.shape)
      ((List.range f.objects.length).map fun k => ⟨k + 1, 0⟩) := by
    rw [results, List.map_map]
    exact places (os := f.objects) (front := [f.stack]) (after := f.pools.map Pool.shape)
      fun o mem => start_near near (.tail _ (List.mem_map_of_mem mem))
  have clean : neat f.results ((List.range f.objects.length).map fun k => ⟨k + 1, 0⟩) = true := by
    refine neat_zero fun o mem => ?_
    obtain ⟨o', mem', rfl⟩ := List.mem_map.mp mem
    exact short o' mem'
  have memory := grabAll_holds (r := r) sound stop_.slots parts clean taken
  rw [results_words] at memory
  split at done
  case h_2 => contradiction
  rename_i ys collected
  cases done
  have values := values_append memory
    (operands_values (r := reg v.regs) collected fun i => (stop_.regs i).later more.extends)
  have arrived : v.pc = BitVec.ofNat 64 stop := by
    rw [stop_.pc, Nat.eq_of_beq_eq_true ended]
    cases stop with
    | zero => exact absurd there (by decide)
    | succ n => rfl
  refine ⟨arrived, fun x no => same x fun both => no both.1, fun i mem => ?_, fun j x at_ => ?_⟩
  · have fine_ := List.all_eq_true.mp kept i mem
    rw [Bool.and_eq_true] at fine_
    have eq := Content.eq_of_beq fine_.1
    have old := start_regs (f := f) (C := C) (m := u.mem) (i := i) (g := g) rfl rfl near equal
      (Nat.blt_eq.mp fine_.2)
    exact content_unique (by rw [eq] at fine_; exact fine_.1) (eq ▸ stop_.regs i)
      (old.later grown.extends)
  · obtain ⟨a, one, two⟩ := values_get values at_
    rw [Extract.eval, ← last, ← ops, one]
    exact (congrArg (·.getD 0) (show a.value _ = some x from two)).symm

end Function

end BtcLean.Impl.ISA.RV64.Tape
