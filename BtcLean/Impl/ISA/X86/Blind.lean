import BtcLean.Impl.ISA.Hiding
import BtcLean.Impl.ISA.Linking
import BtcLean.Impl.ISA.RV64.Blind
import BtcLean.Impl.ISA.X86.Calling

/-!
  # x86-64 code that cannot see some ranges

  Permissions that include no byte of a range rule out each access to it. So
  the code behaves the same for each content of the range. It fetches no
  instruction from there, and it neither loads nor stores there.

  Checked claims:
  * `CheckedStep.unhide`: a step with the ranges out of sight is a step on the
    whole memory, and it writes only where it may.
  * `Served.unhide`: the same for a run whose library functions do not see the
    ranges either.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

/-- The state with the bytes of `blank` in the ranges `rs`. -/
def hidden (rs : List (Word × Nat)) (blank : Memory) (s : State) : State :=
  { s with mem := hide rs blank s.mem }

variable {p q : Permissions} {rs : List (Word × Nat)} {blank : Memory} {s t : State}
  {lib low : Library} {post : State → Prop} {permit : Word → Prop} {a : Word} {n : Nat}

/-- An accessible range misses them. -/
theorem UserSpan.sees (h : UserSpan permit a n) (out : ∀ x, permit x → Outside rs x) :
    Clear rs a n := fun r mem i lt => out _ (h.2 i lt).2 r mem

/-- Larger permissions include the access. -/
theorem UserSpan.mono {wide : Word → Prop} (h : UserSpan permit a n)
    (le : ∀ x, permit x → wide x) : UserSpan wide a n :=
  ⟨h.1, fun i lt => ⟨(h.2 i lt).1, le _ (h.2 i lt).2⟩⟩

/-- A decode consumes no more than its budget and does not depend on it. -/
private theorem decode_exact {bytes : Nat → List (BitVec 8)} {op : Instruction} {k : Nat}
    (h : firstDecode bytes k = some (op, n)) : n ≤ k ∧ firstDecode bytes n = some (op, n) := by
  induction k with
  | zero => cases h
  | succ k ih =>
    cases old : firstDecode bytes k with
    | some r =>
      have same := h
      rw [firstDecode, old] at same
      cases same
      exact ⟨(ih old).1.trans k.le_succ, (ih old).2⟩
    | none =>
      have same := h
      rw [firstDecode, old] at same
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp same
      cases eq
      exact ⟨le_rfl, h⟩

/-- A fetch does not depend on them. -/
private theorem fetch_hidden {op : Instruction}
    (h : firstDecode (parcels (hide rs blank s.mem) s.pc) 15 = some (op, n))
    (gap : Clear rs s.pc n) : firstDecode (parcels s.mem s.pc) 15 = some (op, n) := by
  obtain ⟨le, exact_⟩ := decode_exact h
  refine firstDecode_stable ((firstDecode_congr fun i short => ?_).trans exact_) le
  exact congrArg List.ofFn (funext fun j =>
    (hide_changes _ fun r mem => gap r mem j.val (by omega)).symm)

private theorem source_hidden {w : Bool} {d : Operand}
    (ok : d.permitted q.readable s (if w then 8 else 4)) (blind : q.Blind rs) :
    source (hidden rs blank s) w d = source s w d := by
  cases d
  case reg | imm => rfl
  all_goals exact hide_read (UserSpan.sees ok blind.readable)

private theorem byte_hidden {d : Operand} (ok : d.permitted q.readable s 1)
    (blind : q.Blind rs) : byteSource (hidden rs blank s) d = byteSource s d := by
  cases d
  case reg | imm => rfl
  all_goals exact hide_read (UserSpan.sees ok blind.readable)

private theorem write_hidden {w : Bool} {d : Operand} {v : Word} {f : Flags}
    (ok : d.permitted q.writable s (if w then 8 else 4)) (blind : q.Blind rs) :
    write { hidden rs blank s with flags := f } w d v =
      (write { s with flags := f } w d v).map (hidden rs blank) := by
  cases d
  case reg | imm => rfl
  all_goals
    simp only [write, hidden, Option.map_some]
    exact congrArg some (congrArg (State.mk _ _ _ · _)
      (hide_store (UserSpan.sees ok blind.writable) v))

/-- Neither does a vector load. -/
private theorem load_hidden {d : Nat} {a : Operand} (blind : q.Blind rs)
    (ok : Allowed q s n (.movdqu d a)) : execute (.movdqu d a) n (hidden rs blank s) =
      (execute (.movdqu d a) n s).map (hidden rs blank) := by
  have see {a : Word} {k : Nat} (h : UserSpan q.readable a k) :
      readLE (hide rs blank s.mem) a k = readLE s.mem a k := hide_read (h.sees blind.readable)
  cases a
  case reg | imm => rfl
  all_goals
    have one := see (ok.field 0 8 (by decide))
    have two := see (ok.field 8 8 (by decide))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at one
    simp only [execute, hidden, addressOf, Option.map, BitVec.ofNat_eq_ofNat] at one two ⊢
    rw [one, two]

/-- Two adjacent stores miss them too. -/
private theorem pair_hidden (blind : q.Blind rs) (ok : UserSpan q.writable a 16) (m : Memory)
    (v w : Word) : storeLE 8 (storeLE 8 (hide rs blank m) a v) (a + 8) w =
      hide rs blank (storeLE 8 (storeLE 8 m a v) (a + 8) w) := by
  have one : UserSpan q.writable a 8 := by simpa using ok.field 0 8 (by decide)
  rw [hide_store (one.sees blind.writable)]
  exact hide_store ((ok.field 8 8 (by decide)).sees blind.writable) w

/-- Neither does a copy of words. -/
private theorem copy_hidden {src dst : Word} {k : Nat} (blind : q.Blind rs)
    (load : UserSpan q.readable src (8 * k)) (store : UserSpan q.writable dst (8 * k))
    (m : Memory) : copyWords (hide rs blank m) src dst k =
      hide rs blank (copyWords m src dst k) := by
  funext x
  unfold copyWords
  by_cases inside : (x - dst).toNat < 8 * k
  · have from_ := blind.readable _ (load.2 _ inside).2
    have into := blind.writable _ (store.2 _ inside).2
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at from_ into
    rw [BitVec.add_comm, BitVec.sub_add_cancel] at into
    exact (ite_eq_left inside).trans ((hide_changes _ from_).trans
      ((hide_changes _ into).trans (ite_eq_left inside)).symm)
  · refine (ite_eq_right inside).trans ?_
    by_cases out : Outside rs x
    · exact (hide_changes _ out).trans ((hide_changes _ out).trans (ite_eq_right inside)).symm
    · exact (hide_inside out).trans (hide_inside out).symm

/-- Neither does a fill. -/
private theorem fill_hidden {dst : Word} {k : Nat} {f : Word → BitVec 8} (blind : q.Blind rs)
    (store : UserSpan q.writable dst k) (m : Memory) :
    (fun x => if (x - dst).toNat < k then f x else hide rs blank m x) =
      hide rs blank fun x => if (x - dst).toNat < k then f x else m x := by
  funext x
  by_cases inside : (x - dst).toNat < k
  · have into := blind.writable _ (store.2 _ inside).2
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at into
    exact (ite_eq_left inside).trans ((hide_changes _ into).trans (ite_eq_left inside)).symm
  · refine (ite_eq_right inside).trans ?_
    by_cases out : Outside rs x
    · exact (hide_changes _ out).trans ((hide_changes _ out).trans (ite_eq_right inside)).symm
    · exact (hide_inside out).trans (hide_inside out).symm

set_option maxHeartbeats 400000 in
-- The proof has one case for each instruction form.
/-- Neither does the effect of an allowed instruction. -/
private theorem execute_hidden {op : Instruction} (blind : q.Blind rs) (ok : Allowed q s n op) :
    execute op n (hidden rs blank s) = (execute op n s).map (hidden rs blank) := by
  have see {a : Word} {k : Nat} (h : UserSpan q.readable a k) :
      readLE (hide rs blank s.mem) a k = readLE s.mem a k := hide_read (h.sees blind.readable)
  have put_ {a : Word} {k : Nat} (h : UserSpan q.writable a k) (m : Memory) (v : Word) :
      storeLE k (hide rs blank m) a v = hide rs blank (storeLE k m a v) :=
    hide_store (h.sees blind.writable) v
  cases op
  case mov w d a =>
    exact (congrArg (write _ w d) (source_hidden ok.1 blind)).trans
      (write_hidden ok.2 blind)
  case add w d a | sub w d a | xor w d a | band w d a =>
    simp only [execute]
    have one := source_hidden (blank := blank) (d := a) ok.1 blind
    have two := source_hidden (blank := blank) (d := d) ok.2.1 blind
    simp only [hidden] at one two ⊢
    simp only [one, two]
    exact write_hidden ok.2.2 blind
  case neg w d | inc w d | dec w d =>
    simp only [execute]
    have two := source_hidden (blank := blank) (d := d) ok.1 blind
    simp only [hidden] at two ⊢
    rw [two]
    exact write_hidden ok.2 blind
  case shl d _ | sar d _ | shr d _ =>
    simp only [execute]
    have two := source_hidden (w := true) (blank := blank) (d := d) ok.1 blind
    simp only [hidden] at two ⊢
    rw [two]
    exact write_hidden (w := true) ok.2 blind
  case test w a b | cmp w a b =>
    simp only [execute]
    have one := source_hidden (blank := blank) (d := a) ok.1 blind
    have two := source_hidden (blank := blank) (d := b) ok.2 blind
    simp only [hidden] at one two ⊢
    rw [one, two]
    rfl
  case testByte | cmpByte | cmpByteReg | cmpRegByte =>
    simp only [execute]
    have one := byte_hidden (blank := blank) ok blind
    simp only [hidden] at one ⊢
    rw [one]
    rfl
  case imulImm w _ a _ | movsxd _ a =>
    simp only [execute]
    first
      | have one := source_hidden (w := w) (blank := blank) (d := a) ok blind
        simp only [hidden] at one ⊢
        rw [one]
        rfl
      | have one := source_hidden (w := false) (blank := blank) (d := a) ok blind
        simp only [hidden] at one ⊢
        rw [one]
        rfl
  case cmov cc d a =>
    have one := source_hidden (w := true) (blank := blank) (d := a) ok blind
    simp only [execute, hidden] at one ⊢
    rw [one]
    cases s.flags.test cc with
    | none => rfl
    | some b => cases b <;> rfl
  case sbb | sbb32 => cases h : s.flags.test 2 <;> (simp [execute, hidden, h]; try rfl)
  case cmova32 => cases h : s.flags.test 7 <;> (simp [execute, hidden, h]; try rfl)
  case cmov32 cc _ _ | jcc cc _ =>
    cases h : s.flags.test cc <;> (simp [execute, hidden, h]; try rfl)
  case setcc cc d =>
    cases h : s.flags.test cc <;> cases d <;> simp only [execute, hidden, h, Option.map]
    exact congrArg some (congrArg (State.mk _ _ _ · _) (put_ ok _ _))
  case storeWord d _ | storeByte d _ | storeImmByte d _ | storeImmWord d _ | movqStore d _
      | movhps d _ =>
    cases d
    case reg | imm | rip => rfl
    exact congrArg some (congrArg (State.mk _ _ _ · _) (put_ ok _ _))
  case movqStack | push | pushImm | call | callRcx | callReg =>
    exact congrArg some (congrArg (State.mk _ _ _ · _) (put_ ok _ _))
  case lockByte _ d _ | addImmByte d _ | borStore _ d _ =>
    cases d
    case reg | imm | rip => rfl
    have one := see ok.1
    simp only [execute, hidden, addressOf, Option.map] at one ⊢
    rw [one]
    exact congrArg some (congrArg (State.mk _ _ _ · _) (put_ ok.2 _ _))
  case pushFrame | pushRbx | callTable | callSlot =>
    simp only [execute, hidden, Option.map]
    rw [see ok.1]
    exact congrArg some (congrArg (State.mk _ _ _ · _) (put_ ok.2 _ _))
  case ret | pop =>
    simp only [execute, hidden, Option.map]
    rw [see ok]
  case cmpWord a _ | testMask a _ =>
    cases a
    case reg | imm | rip => rfl
    all_goals
      have one := see ok
      simp only [execute, hidden, addressOf, Option.map] at one ⊢
      rw [one]
  case jmpMem a | movzx _ _ a =>
    cases a
    case reg | imm => rfl
    all_goals
      have one := see ok
      simp only [execute, hidden, addressOf, write, Option.map] at one ⊢
      rw [one]
  case movdqu => exact load_hidden blind ok
  case lea _ _ a => cases a <;> rfl
  case movdqaRip | movdqaStack | movdqaFrame =>
    have one := see (ok.2.field 0 8 (by decide))
    have two := see (ok.2.field 8 8 (by decide))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at one
    simp only [execute, hidden, BitVec.ofNat_eq_ofNat] at one two ⊢
    split
    · next even =>
      rw [one, two]
      refine (ite_eq_left even).trans ?_
      rfl
    · next odd => exact absurd ok.1 odd
  case movups d _ =>
    cases d
    case reg | imm | rip => rfl
    exact congrArg some (congrArg (State.mk _ _ _ · _) (pair_hidden blind ok _ _ _))
  case movaps d _ =>
    cases d
    case reg | imm | rip => rfl
    simp only [execute]
    split
    · next even =>
      rw [ite_eq_left (by exact even)]
      exact congrArg some (congrArg (State.mk _ _ _ · _) (pair_hidden blind ok _ _ _))
    · next odd => rw [ite_eq_right (by exact odd)]; rfl
  case repMovsq =>
    simp only [execute]
    split
    · next clean =>
      rw [ite_eq_left (by exact clean)]
      exact congrArg some (congrArg (State.mk _ _ _ · _) (copy_hidden blind ok.1 ok.2 _))
    · next odd => rw [ite_eq_right (by exact odd)]; rfl
  case repStosq | repStosd =>
    simp only [execute]
    split
    · next clean =>
      rw [ite_eq_left (by exact clean)]
      exact congrArg some (congrArg (State.mk _ _ _ · _) (fill_hidden blind ok _))
    · next odd => rw [ite_eq_right (by exact odd)]; rfl
  all_goals rfl

/-- Larger permissions allow the access of an operand. -/
private theorem permitted_mono {wide : Word → Prop} {d : Operand} {k : Nat}
    (h : d.permitted permit s k) (le : ∀ x, permit x → wide x) : d.permitted wide s k := by
  cases d
  case reg | imm => trivial
  all_goals exact UserSpan.mono h le

/-- Larger permissions allow each instruction that the smaller ones allow. -/
theorem Allowed.mono {op : Instruction} (h : Allowed q s n op) (le : q.Within p) :
    Allowed p s n op := by
  have load {d : Operand} {t : State} {k : Nat} (h : d.permitted q.readable t k) :
      d.permitted p.readable t k := permitted_mono h le.2.1
  have store {d : Operand} {t : State} {k : Nat} (h : d.permitted q.writable t k) :
      d.permitted p.writable t k := permitted_mono h le.2.2
  cases op
  all_goals first
    | trivial
    | exact load h
    | exact store h
    | exact UserSpan.mono h le.2.1
    | exact UserSpan.mono h le.2.2
    | exact ⟨load h.1, load h.2⟩
    | exact ⟨load h.1, store h.2⟩
    | exact ⟨load h.1, load h.2.1, store h.2.2⟩
    | exact ⟨UserSpan.mono h.1 le.2.1, UserSpan.mono h.2 le.2.2⟩
    | exact ⟨h.1, UserSpan.mono h.2 le.2.1⟩

/-- A step that does not see the ranges is a step on the whole memory. It
leaves them alone. -/
theorem CheckedStep.unhide (h : CheckedStep q (hidden rs blank s) t) (blind : q.Blind rs)
    (le : q.Within p) :
    ∃ u, CheckedStep p s u ∧ hidden rs blank u = t ∧ q.Unwritten s.mem u.mem := by
  obtain ⟨op, n, dec, some_, ex, ok, done, user⟩ := h
  replace ok : Allowed q s n op := by
    cases op <;> exact ok
  rw [execute_hidden (s := s) (blank := blank) blind ok] at done
  obtain ⟨u, run, rfl⟩ := Option.map_eq_some_iff.mp done
  have code := fetch_hidden dec (UserSpan.sees ex blind.executable)
  exact ⟨u, ⟨op, n, code, some_, ex.mono le.1, ok.mono le, run, user⟩, rfl, fun x no =>
    CheckedTrace.frame (p := q) (.single ⟨op, n, code, some_, ex, ok, run, user⟩) no⟩

/-- A call whose link misses the ranges is the same call with the ranges out of
sight. -/
theorem Calling.hidden {sp fs pc back : Word} {g : Nat → Word} {m : Memory}
    (h : Calling sp fs g m pc back s) (gap : Clear rs (sp - 8) 8) :
    Calling sp fs g (hide rs blank m) pc back (X86.hidden rs blank s) :=
  ⟨h.pc, h.tls, by rw [hide_store gap, ← h.mem]; rfl, h.top, h.kept⟩

/-- The library `low` answers the calls of `lib` on the whole memory. Its
functions do not depend on the ranges. They write only where their caller
could write. -/
def Behind (q : Permissions) (rs : List (Word × Nat)) (blank : Memory) (lib low : Library) :
    Prop :=
  ∀ s, lib.ready (hidden rs blank s) → low.ready s ∧ (∃ t, low.reply s t) ∧
    ∀ t, low.reply s t →
      lib.reply (hidden rs blank s) (hidden rs blank t) ∧ q.Unwritten s.mem t.mem

/-- A run that does not see the ranges is a run on the whole memory. It
leaves them alone. -/
theorem Served.unhide (h : Served q lib post (hidden rs blank s)) (blind : q.Blind rs)
    (le : q.Within p) (behind : Behind q rs blank lib low) :
    Served p low (fun t => post (hidden rs blank t) ∧ q.Unwritten s.mem t.mem) s := by
  refine ISA.Served.link (view := hidden rs blank) h (fun u t one kept => ?_)
    (fun u ready kept => ?_) .refl
  · obtain ⟨v, step, seen, same⟩ := one.unhide blind le
    exact ⟨v, step, seen, kept.trans same⟩
  · obtain ⟨admitted, some, allowed⟩ := behind u ready
    exact .call admitted some fun t reply =>
      .done ⟨(allowed t reply).1, kept.trans (allowed t reply).2⟩

end BtcLean.Impl.ISA.X86
