import BtcLean.Impl.ISA.RV64.GoRuntime

/-!
  # The allocations of the P2SH runtime model on RV64

  Checked claims:
  * Every allocation of the model returns a fresh buffer with the stated
    contents if there is room.
  * One library meets all allocation contracts of a P2SH spend.
-/

namespace BtcLean.Impl.ISA.RV64.Runtime

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {own : Library} {p : Permissions} {A : GoBump writerAssert} {m : Memory} {s t u : State}
  {n depth : Nat} {sp a b c : Word} {rs : List (Word × Nat)} {f : Nat → BitVec 8}
  {result post : State → Prop}

/-- The records can be read, and checked code cannot write them. The arena can be
read and written. -/
def Usable (p : Permissions) (A : GoBump writerAssert) : Prop :=
  (∀ x, A.Record x → p.readable x) ∧ (∀ x : Word, A.low ≤ x.toNat → x.toNat < A.low + 8 * A.size →
    p.readable x ∧ p.writable x) ∧ ∀ x, A.Record x → ¬p.writable x

/-- A byte outside the writable ones lies outside every writable range. -/
theorem unwritten {dst x : Word} {k : Nat} (write : Span p.writable dst k)
    (no : ¬p.writable x) : Outside [(dst, k)] x := fun r one => by
  obtain rfl := List.mem_singleton.mp one
  dsimp only
  by_contra! inside
  have yes := write.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at yes
  exact no yes

/-- Equal memory is a kept memory. -/
theorem kept_same : Kept p A m m := ⟨fun _ _ _ => rfl, .inl fun _ _ => rfl⟩

/-- Writes to a writable range keep everything else. -/
theorem kept_range {dst : Word} {k : Nat} {out : Memory} (u : Usable p A)
    (h : Changes [(dst, k)] m out) (own : Span p.writable dst k) : Kept p A m out :=
  ⟨fun x no _ => h x (unwritten own no), .inl fun x mine => h x (unwritten own (u.2.2 x mine))⟩

/-- The records may get new valid values. -/
theorem kept_settle {k : Nat} (le : k ≤ A.size) : Kept p A m (A.settle m k) :=
  ⟨fun _ _ off => GoBump.settle_off off, .inr (GoBump.valid_settle le fun _ _ => rfl)⟩

/-- An allocation leaves valid records. -/
theorem kept_take (u : Usable p A) (room : A.strict.charge n ≤ A.strict.room m)
    (f : Nat → BitVec 8) : Kept p A m (A.take m n f) := by
  have wide : A.heap.charge n ≤ A.heap.room m := room.trans GoBump.strict_le
  change 8 * ((n + 7) / 8) ≤ 8 * (A.size - A.used m) at wide
  have stop := A.stop
  have top : (A.top m).toNat = A.low + 8 * A.used m ∨ n = 0 := by
    have low : A.used m ≤ A.size := min_le_left _ _
    rw [GoBump.top, word, BitVec.toNat_ofNat]
    omega
  refine ⟨fun x no off => ?_, .inr (GoBump.valid_take (by omega))⟩
  rw [GoBump.take, ite_eq_right fun inside => no (u.2.1 x ?_ ?_).2, GoBump.settle_off off]
  all_goals
    have := x.isLt
    rw [BitVec.toNat_sub] at inside
    omega

/-- The library is ready for a planned reply that fits. -/
theorem ready (eq : plan A s = some (n, t)) (room : A.strict.charge n ≤ A.strict.room s.mem)
    (kept : Kept p A s.mem t.mem) : (library own p A).ready s :=
  .inr ⟨by simp [eq], n, t, eq, room, kept⟩

/-- A planned reply that fits is a reply of the library. -/
theorem planned (eq : plan A s = some (n, t)) (room : A.strict.charge n ≤ A.strict.room s.mem)
    (kept : Kept p A s.mem t.mem) : (library own p A).reply s t :=
  ⟨fun none => by simp [eq] at none, fun _ => ⟨n, eq, room, kept⟩⟩

/-- The reply is the planned one, and there was room for it. -/
theorem replied (eq : plan A s = some (n, t)) (reply : (library own p A).reply s u) :
    u = t ∧ A.strict.charge n ≤ A.strict.room s.mem := by
  obtain ⟨k, same, room, -⟩ := reply.2 (by simp [eq])
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (same.symm.trans eq))
  exact ⟨rfl, room⟩

/-- A planned reply that fits answers the call. -/
theorem answer (eq : plan A s = some (n, t)) (room : A.strict.charge n ≤ A.strict.room s.mem)
    (kept : Kept p A s.mem t.mem) (h : result t) : Answers (library own p A) s result :=
  ⟨ready eq room kept, ⟨t, planned eq room kept⟩, fun _ reply => (replied eq reply).1 ▸ h⟩

/-- A call that allocates nothing always has room. -/
theorem free : A.strict.charge 0 ≤ A.strict.room m := Nat.zero_le _

/-- The library is ready for an allocation. -/
theorem readyTake {x y z : Word} {f : Nat → BitVec 8} (u : Usable p A)
    (eq : plan A s = some (n, ret s x y z (A.take s.mem n f)))
    (room : A.strict.charge n ≤ A.strict.room s.mem) : (library own p A).ready s :=
  ready eq room (kept_take u room f)

/-- An allocation with room has its reply. -/
theorem planTake {x y z : Word} {f : Nat → BitVec 8} (u : Usable p A)
    (eq : plan A s = some (n, ret s x y z (A.take s.mem n f)))
    (room : A.strict.charge n ≤ A.strict.room s.mem) :
    (library own p A).reply s (ret s x y z (A.take s.mem n f)) :=
  planned eq room (kept_take u room f)

/-- An allocation with room answers the call. -/
theorem answerTake {x y z : Word} {f : Nat → BitVec 8} (u : Usable p A)
    (eq : plan A s = some (n, ret s x y z (A.take s.mem n f)))
    (room : A.strict.charge n ≤ A.strict.room s.mem)
    (h : result (ret s x y z (A.take s.mem n f))) : Answers (library own p A) s result :=
  answer eq room (kept_take u room f) h

/-- An allocation takes free words, and its bytes have the stated contents. -/
theorem take_spec (u : Usable p A) (room : A.strict.charge n ≤ A.strict.room m)
    (f : Nat → BitVec 8) :
    (A.top m).toNat % 8 = 0 ∧ Span p.readable (A.top m) n ∧ Span p.writable (A.top m) n ∧
      (∀ i, i < n → ¬A.strict.live m (A.top m + word i)) ∧
      (∀ i, i < n → A.strict.live (A.take m n f) (A.top m + word i)) ∧
      (∀ i, i < n → A.take m n f (A.top m + word i) = f i) ∧
      GoEffect p writerAssert A.strict sp rs (A.strict.charge n) m (A.take m n f) := by
  have wide : A.heap.charge n ≤ A.heap.room m := room.trans GoBump.strict_le
  obtain ⟨lined, read, write, fresh, live, bytes, effect⟩ :=
    A.take_spec (p := p) (sp := sp) (rs := rs) u.1 u.2.1 wide f
  refine ⟨lined, read, write, fresh, live, bytes, GoBump.strict_effect effect fun _ => ?_⟩
  refine GoBump.valid_take ?_
  change 8 * ((n + 7) / 8) ≤ 8 * (A.size - A.used m) at wide
  omega

/-- The plan of makeslice. -/
theorem plan_slice (pc : s.pc = btcdRV64MakeSliceBase)
    (h : width (s.regs 10) * (s.regs 12).toNat = n) :
    plan A s = some (n, ret s (A.top s.mem) 0 0 (A.take s.mem n fun _ => 0)) := by
  subst h
  unfold plan
  dsimp only
  rw [pc, ite_eq_right (by decide), ite_eq_left rfl]

/-- The plan of newobject. -/
theorem plan_object (pc : s.pc = btcdRV64NewObjectBase) (h : object (s.regs 10) = n) :
    plan A s = some (n, ret s (A.top s.mem) 0 0 (A.take s.mem n fun _ => 0)) := by
  subst h
  unfold plan
  dsimp only
  rw [pc]
  iterate 2 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]

/-- The plan of convT. -/
theorem plan_boxed (pc : s.pc = btcdRV64ConvTBase) :
    let free := skip (A.top s.mem) (s.regs 2)
    plan A s = some (free + 24, ret s (A.top s.mem + word free) 0 0
      (A.take s.mem (free + 24) fun i => s.mem (s.regs 11 + word (i - free)))) := by
  unfold plan
  dsimp only
  rw [pc]
  iterate 3 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]

/-- For a call from the stack, the box is the next object. -/
theorem plan_box (pc : s.pc = btcdRV64ConvTBase) (high : A.floor ≤ (s.regs 2).toNat)
    (room : 24 ≤ A.strict.room s.mem) :
    plan A s = some (24, ret s (A.top s.mem) 0 0
      (A.take s.mem 24 fun i => s.mem (s.regs 11 + word i))) := by
  have near : skip (A.top s.mem) (s.regs 2) = 0 := by
    have wide := room.trans GoBump.strict_le
    change 24 ≤ 8 * (A.size - A.used s.mem) at wide
    have stop := A.stop.1
    refine ite_eq_left (.inl ?_)
    rw [GoBump.top, word, BitVec.toNat_ofNat]
    have := Nat.mod_le (A.low + 8 * A.used s.mem) (2 ^ 64)
    omega
  rw [plan_boxed pc, near]
  simp only [word, Nat.zero_add, Nat.sub_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]

/-- The plan of growslice for a full table of slices. It doubles the table. -/
theorem plan_grow (pc : s.pc = btcdRV64GrowSliceBase)
    (type : s.regs 14 = btcdRV64ByteSliceTypeBase) :
    plan A s = some (48 * (s.regs 12).toNat, ret s (A.top s.mem) (s.regs 11) (2 * s.regs 12)
      (A.take s.mem (48 * (s.regs 12).toNat) fun i => s.mem (s.regs 10 + word i))) := by
  unfold plan
  dsimp only
  rw [pc]
  iterate 4 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl, type]
  iterate 2 rw [ite_eq_right (by decide)]

/-- The plan of growslice for the list of scripts. -/
theorem plan_list {H : GoHeap} (call : GrowListCall p H s) :
    plan A s = some (96, ret s (A.top s.mem) 3 4
      (A.take s.mem 96 fun i => s.mem (s.regs 10 + word i))) := by
  rw [plan_grow call.pc call.type.1, call.size.1, call.size.2.1]
  rfl

/-- The bytes of two joined strings. -/
def joined (s : State) (i : Nat) : BitVec 8 :=
  if i < (s.regs 12).toNat then s.mem (s.regs 11 + word i)
  else s.mem (s.regs 13 + word (i - (s.regs 12).toNat))

/-- The plan of concatstring2. -/
theorem plan_concat (pc : s.pc = btcdRV64ConcatString2Base) :
    plan A s = some ((s.regs 12).toNat + (s.regs 14).toNat, ret s (A.top s.mem) 0 0
      (A.take s.mem ((s.regs 12).toNat + (s.regs 14).toNat) (joined s))) := by
  unfold plan
  dsimp only
  rw [pc]
  iterate 5 rw [ite_eq_right (by decide)]
  rw [ite_eq_left rfl]
  rfl

private theorem small {v : Word} {k : Nat} (h : v = word k) (lt : k < 2 ^ 63) : v.toNat = k := by
  rw [h, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem outside {x : Word} : Outside [] x := fun _ h => absurd h List.not_mem_nil

private theorem spared {x : Word} {k : Nat} (h : k ≤ (x - a).toNat) : Outside [(a, k)] x :=
  fun r one => by obtain rfl := List.mem_singleton.mp one; exact h

/-- The library allocates byte slices. -/
theorem allocates (u : Usable p A) : Allocates p (library own p A) A.strict := by
  have eq {s : State} {cap : Nat} (call : SliceCall p cap s) := plan_slice (A := A) (n := cap)
    call.pc (by rw [call.type.1, small call.size.1 call.size.2]; exact Nat.one_mul _)
  refine ⟨fun s cap call room => readyTake u (eq call) room,
    fun s cap call room => ⟨_, planTake u (eq call) room⟩,
    fun s t cap call reply => ?_⟩
  obtain ⟨rfl, room⟩ := replied (eq call) reply
  obtain ⟨-, read, write, fresh, live, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u room fun _ => 0
  exact ⟨rfl, rfl, rfl, read, write, fresh, live, effect.grown,
    fun x safe => effect.kept x safe outside⟩

private theorem width_eq {e : Element} (known : e ∈ elements) : width e.base = e.width := by
  revert e
  decide

/-- It allocates tables of records. -/
theorem tables (u : Usable p A) : MakesTables p (library own p A) A.strict := by
  have eq {s : State} {e : Element} {n : Nat} (call : TableCall p e n s) :=
    plan_slice (A := A) (n := e.width * n) call.pc
      (by rw [call.type.1, width_eq call.known, small call.size.2.1 call.size.2.2])
  refine ⟨fun s e n call room => readyTake u (eq call) room,
    fun s e n call room => ⟨_, planTake u (eq call) room⟩,
    fun s t e n call reply => ?_⟩
  obtain ⟨rfl, room⟩ := replied (eq call) reply
  obtain ⟨lined, read, write, fresh, live, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u room fun _ => 0
  exact ⟨⟨rfl, rfl, rfl, read, write, fresh, live, effect.grown,
    fun x safe => effect.kept x safe outside⟩, lined⟩

/-- It copies a script error to the heap. -/
theorem boxes (u : Usable p A) : Boxes p (library own p A) A.strict := by
  refine ⟨fun s call high room => readyTake u (plan_box call.pc high room) room,
    fun s call high room => ⟨_, planTake u (plan_box call.pc high room) room⟩,
    fun s t call high reply => ?_⟩
  have least : 24 ≤ A.strict.room s.mem := by
    have := (replied (plan_boxed call.pc) reply).2
    change 8 * _ ≤ _ at this
    omega
  obtain ⟨rfl, room⟩ := replied (plan_box call.pc high least) reply
  obtain ⟨lined, read, -, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u room fun i => s.mem (s.regs 11 + word i)
  exact ⟨rfl, rfl, rfl, ⟨lined, read⟩, fresh, live, bytes, effect.grown,
    fun x safe _ => effect.kept x safe outside⟩

/-- It extends the list of scripts. -/
theorem grows (u : Usable p A) : GrowsList p (library own p A) A.strict := by
  refine ⟨fun s call room => readyTake u (plan_list call) room,
    fun s call room => ⟨_, planTake u (plan_list call) room⟩,
    fun s t call reply => ?_⟩
  obtain ⟨rfl, room⟩ := replied (plan_list call) reply
  obtain ⟨lined, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u room fun i => s.mem (s.regs 10 + word i)
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, lined, read, write, fresh, live,
    fun i hi => bytes i (by omega), effect.grown, fun x safe _ => effect.kept x safe outside⟩

/-- It allocates the 20 bytes of a Hash160 result. -/
theorem creates (u : Usable p A) : CreatesHash p (library own p A) A.strict := by
  have eq {s : State} (call : HashObjectCall p s) := plan_object (A := A) (n := 20) call.pc
    (by rw [call.type.1]; decide)
  refine ⟨fun s call room => readyTake u (eq call) room,
    fun s call room => ⟨_, planTake u (eq call) room⟩,
    fun s t call reply => ?_⟩
  obtain ⟨rfl, room⟩ := replied (eq call) reply
  obtain ⟨-, read, write, fresh, live, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u room fun _ => 0
  exact ⟨rfl, rfl, rfl, read, write, fresh, live, effect.grown,
    fun x safe _ => effect.kept x safe outside⟩

/-- It allocates the 32 bytes of a signature hash. -/
theorem digests (u : Usable p A) : Creates p (library own p A) A.strict := by
  have eq {s : State} (call : ObjectCall p s) := plan_object (A := A) (n := 32) call.pc
    (by rw [call.type.1]; decide)
  refine ⟨fun s call room => readyTake u (eq call) room,
    fun s call room => ⟨_, planTake u (eq call) room⟩,
    fun s t call reply => ?_⟩
  obtain ⟨rfl, room⟩ := replied (eq call) reply
  obtain ⟨-, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u room fun _ => 0
  exact ⟨rfl, rfl, rfl, read, write, fresh, live, bytes, effect.grown,
    fun x safe => effect.kept x safe outside⟩

/-- It allocates the target of errors.As. -/
theorem targets (u : Usable p A) : MakesTarget p (library own p A) A.strict := by
  have eq {s : State} (call : TargetCall p s) := plan_object (A := A) (n := 24) call.pc
    (by rw [call.type.1]; decide)
  refine ⟨fun s call room => readyTake u (eq call) room,
    fun s call room => ⟨_, planTake u (eq call) room⟩,
    fun s t call reply => ?_⟩
  obtain ⟨rfl, room⟩ := replied (eq call) reply
  obtain ⟨-, read, write, fresh, live, -, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := []) u room fun _ => 0
  exact ⟨rfl, rfl, rfl, ⟨read, write⟩, fresh, live, effect.grown,
    fun x safe _ => effect.kept x safe outside⟩

/-- It joins two strings. -/
theorem concats (u : Usable p A) : Concats p (library own p A) A.strict := by
  refine ⟨fun s call room => readyTake u (plan_concat call.pc) room,
    fun s call room => ⟨_, planTake u (plan_concat call.pc) room⟩,
    fun s t call reply => ?_⟩
  obtain ⟨rfl, room⟩ := replied (plan_concat call.pc) reply
  obtain ⟨-, -, -, -, -, -, effect⟩ := take_spec (sp := s.regs 2) (rs := []) u room (joined s)
  exact ⟨rfl, rfl, rfl, effect.grown, fun x safe _ => effect.kept x safe outside⟩

/-- It allocates the objects of the signature hashes. -/
theorem makes (u : Usable p A) : GoType.Makes p (library own p A) A.strict depth := by
  intro k I start s e type _ _ room
  have eq := plan_object (A := A) (n := k.size) e.pc (by rw [type]; cases k <;> decide)
  obtain ⟨lined, read, write, fresh, live, bytes, effect⟩ :=
    take_spec (sp := s.regs 2) (rs := [(s.regs 2 + 8, 8)]) u room fun _ => 0
  exact answerTake u eq room
    ⟨⟨rfl, rfl, rfl⟩, fun _ => lined, read, write, fresh, live, bytes, effect⟩

end BtcLean.Impl.ISA.RV64.Runtime
