import BtcLean.Impl.ISA.RV64.WideMachine
import BtcLean.Impl.ISA.X86.Access
import BtcLean.Impl.ISA.X86.Wide.DecodeLocal
import BtcLean.Impl.ISA.X86.Wide.Machine

/-!
  # Checked steps of the wide x86-64 machine

  A step fetches one instruction from executable memory, checks that the
  program may read and write its memory operands, and executes it. Aligned
  vector moves and the memory operands of the other vector operations need an
  address that is a multiple of 16. All addresses are in the low canonical
  half.

  A step of the first x86-64 model is also a step here, so its theorems about
  the script code can be used in the same run.

  Checked claims:
  * The address of an instruction determines the instruction.
  * A step changes only writable bytes. The memory of a run is `Frozen`.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)

/-- A user address in the low half of the address space. -/
def Canonical (x : Word) : Prop := x.toNat < 2 ^ 47

/-- The addresses that the program may read. -/
def reads (p : Permissions) (x : Word) : Prop := Canonical x ∧ p.readable x

/-- The addresses that the program may write. -/
def writes (p : Permissions) (x : Word) : Prop := Canonical x ∧ p.writable x

/-- The same permissions, restricted to the low half. A predicate over
permissions describes the memory of this machine if it is about `user p`. -/
abbrev user (p : Permissions) : Permissions where
  executable x := Canonical x ∧ p.executable x
  readable := reads p
  writable := writes p
  protectedCode x h no := p.protectedCode x h.2 no.2

/-- An operand of `k` bytes may be used. -/
def Reaches (permit : Word → Prop) (s : State) (k : Nat) : Operand → Prop
  | .reg _ | .imm _ => True
  | .rip d => Span permit (s.pc + d) k
  | .mem f b i c d => Span permit (addressOf s f b i c d) k

/-- An operand may be read and written. -/
def Modifies (p : Permissions) (s : State) (k : Nat) (a : Operand) : Prop :=
  Reaches (reads p) s k a ∧ Reaches (writes p) s k a

/-- A vector operand may be used. -/
def Vector (permit : Word → Prop) (s : State) (aligned : Bool) : Operand → Prop
  | .reg _ | .imm _ => True
  | .rip d => if aligned then DataAccess permit (s.pc + d) 16 else Span permit (s.pc + d) 16
  | .mem f b i c d =>
    if aligned then DataAccess permit (addressOf s f b i c d) 16
    else Span permit (addressOf s f b i c d) 16

/-- The next word on the stack may be written. -/
def Pushes (p : Permissions) (s : State) : Prop := Span (writes p) (s.regs 4 - 8) 8

/-- The program may use the memory operands of an instruction of `len` bytes. -/
def Allowed (p : Permissions) (len : Nat) (s : State) (op : Instruction) : Prop :=
  let s := { s with pc := s.pc + BitVec.ofNat 64 len }
  match op with
  | .nop | .lea .. | .signs _ | .bswap .. | .jcc .. | .jmp _ | .merge .. | .shiftLanes ..
  | .shiftBytes .. => True
  | .alu op n d a => (match op with
      | .cmp => Reaches (reads p) s (n / 8) d
      | _ => Modifies p s (n / 8) d) ∧ Reaches (reads p) s (n / 8) a
  | .test n a b => Reaches (reads p) s (n / 8) a ∧ Reaches (reads p) s (n / 8) b
  | .not n d | .neg n d | .inc n d | .dec n d | .turn _ n d _ | .double _ n d _ _
  | .bts n d _ | .btr n d _ | .btc n d _ | .xchg n d _ | .xadd n d _ | .cmpxchg n d _ =>
    Modifies p s (n / 8) d
  | .mov n d a => Reaches (reads p) s (n / 8) a ∧ Reaches (writes p) s (n / 8) d
  | .setcc _ d => Reaches (writes p) s 1 d
  | .extend _ n _ _ a | .cmov _ n _ a | .mul _ n a | .div _ n a | .bt n a _ | .bsf n _ a
  | .bsr n _ a | .tzcnt n _ a | .load n _ a | .toReal n _ a => Reaches (reads p) s (n / 8) a
  | .imul n _ a b => Reaches (reads p) s (n / 8) a ∧ Reaches (reads p) s (n / 8) b
  | .push a | .invoke a => Reaches (reads p) s 8 a ∧ Pushes p s
  | .pop _ | .ret => Span (reads p) (s.regs 4) 8
  | .leave => Span (reads p) (s.regs 5) 8
  | .jump a => Reaches (reads p) s 8 a
  | .call _ => Pushes p s
  | .repStosq => Span (writes p) (s.regs 7) (8 * (s.regs 1).toNat)
  | .repStosd => Span (writes p) (s.regs 7) (4 * (s.regs 1).toNat)
  | .repMovsq => Span (reads p) (s.regs 6) (8 * (s.regs 1).toNat) ∧
      Span (writes p) (s.regs 7) (8 * (s.regs 1).toNat)
  | .move aligned d a => Vector (reads p) s aligned a ∧ Vector (writes p) s aligned d
  | .store n d _ => Reaches (writes p) s (n / 8) d
  | .half _ _ a | .real _ _ a | .ofReal _ _ a | .compareReal _ a => Reaches (reads p) s 8 a
  | .storeHalf _ d _ => Reaches (writes p) s 8 d
  | .lanes _ _ a | .shuffle _ a _ | .shufpd _ a _ => Vector (reads p) s true a

/-- A step of one instruction. The processor accepts at most 15 bytes. -/
def WideStep (p : Permissions) (s t : State) : Prop :=
  ∃ op len, decode (parcels s.mem s.pc len) = some (op, []) ∧ 0 < len ∧ len ≤ 15 ∧
    Span (fun x => Canonical x ∧ p.executable x) s.pc len ∧ Allowed p len s op ∧
    execute op len s = some t ∧ Canonical t.pc

/-- A checked step of the first model or of the wide one. -/
def Step (p : Permissions) (s t : State) : Prop := CheckedStep p s t ∨ WideStep p s t

/-- A finite run. -/
abbrev Trace (p : Permissions) := Relation.ReflTransGen (Step p)

variable {p : Permissions} {s t u : State} {x : Word} {m heap : Memory}

/-- A run of the first model is a run here. -/
theorem Trace.of (h : CheckedTrace p s t) : Trace p s t :=
  Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ h

/-- The shorter fetch is the front of the longer one. -/
private theorem parcels_append (m : Memory) (pc : Word) (n k : Nat) :
    ∃ more, parcels m pc (n + k) = parcels m pc n ++ more :=
  ⟨_, List.ofFn_add⟩

/-- An instruction address determines the instruction and its length. -/
theorem fetch_unique {pc : Word} {a b : Instruction} {n k : Nat}
    (one : decode (parcels m pc n) = some (a, [])) (two : decode (parcels m pc k) = some (b, [])) :
    a = b ∧ n = k := by
  have wlog_ {a b : Instruction} {n k : Nat} (le : k ≤ n)
      (one : decode (parcels m pc n) = some (a, []))
      (two : decode (parcels m pc k) = some (b, [])) : a = b ∧ n = k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨more, eq⟩ := parcels_append m pc k d
    obtain ⟨same, bytes⟩ := decode_unique one two eq
    exact ⟨same, by simpa [parcels] using congrArg List.length bytes⟩
  rcases Nat.le_total k n with le | le
  · exact wlog_ le one two
  · exact (wlog_ le two one).imp Eq.symm Eq.symm

/-- The wide machine is deterministic. -/
theorem WideStep.unique (h : WideStep p s t) (k : WideStep p s u) : t = u := by
  obtain ⟨a, n, one, _, _, _, _, ha, _⟩ := h
  obtain ⟨b, i, two, _, _, _, _, hb, _⟩ := k
  obtain ⟨rfl, rfl⟩ := fetch_unique one two
  exact Option.some.inj (ha.symm.trans hb)

/-- A store to writable memory leaves the other bytes unchanged. -/
theorem store_kept {a : Word} {n : Nat} (h : Span (writes p) a n) (out : ¬writes p x)
    (m : Memory) (v : Word) : storeLE n m a v x = m x :=
  h.store_outside out m v

private theorem write_kept {n : Nat} {d : Operand} {v : BitVec n}
    (h : Reaches (writes p) s (n / 8) d) (out : ¬writes p x) :
    (write s n d v).mem x = s.mem x := by
  cases d <;> first | rfl | exact store_kept h out _ _

private theorem finish_kept {n : Nat} {d : Operand} {v : BitVec n} {f : Flags}
    (h : Reaches (writes p) s (n / 8) d) (out : ¬writes p x) :
    (finish s n d v f).mem x = s.mem x := by
  cases d <;> first | rfl | exact store_kept h out _ _

private theorem vector_kept {d : Operand} {aligned : Bool} {v w : Word}
    (h : Vector (writes p) s aligned d) (out : ¬writes p x) (mem : inMemory d = true) :
    storeLE 8 (storeLE 8 s.mem (location s d) v) (location s d + 8) w x = s.mem x := by
  have span : Span (writes p) (location s d) 16 := by
    cases d <;> first | contradiction | skip
    all_goals
      simp only [Vector] at h
      split at h <;> first | exact h.2 | exact h
  have lo := span.field 0 8 (by decide)
  rw [show location s d + BitVec.ofNat 64 0 = location s d from BitVec.add_zero _] at lo
  exact (store_kept (span.field 8 8 (by decide)) out _ _).trans (store_kept lo out _ _)

private theorem repeat_kept {a : Word} {n : Nat} {v : BitVec 8} (h : Span (writes p) a n)
    (out : ¬writes p x) : (if (x - a).toNat < n then v else m x) = m x := by
  refine ite_eq_right fun inside => ?_
  have bad := h.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact absurd bad out

private theorem alu_kept {n : Nat} {d : Operand} {v w : BitVec n} {op : Alu}
    (h : op ≠ .cmp → Reaches (writes p) s (n / 8) d) (done : alu s n d v w op = some t)
    (out : ¬writes p x) : t.mem x = s.mem x := by
  cases op
  case cmp => cases done; rfl
  case adc | sbb =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp done
    exact finish_kept (h nofun) out
  all_goals cases done; exact finish_kept (h nofun) out

private theorem turn_kept {n k : Nat} {d : Operand} {v : BitVec n} {op : Turn}
    (h : Reaches (writes p) s (n / 8) d) (done : turn s n d v k op = some t)
    (out : ¬writes p x) : t.mem x = s.mem x := by
  cases op
  case rcl | rcr =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp done
    exact finish_kept h out
  all_goals cases done; exact finish_kept h out

private theorem filled_kept {k : Nat} (h : heap x = s.mem x)
    (done : filled s k heap = some t) : t.mem x = s.mem x := by
  unfold filled at done
  split at done <;> cases done
  exact h

private theorem scan_kept {n i k : Nat} {v : BitVec n} (done : scan s n i v k = some t) :
    t.mem x = s.mem x := by
  unfold scan at done
  repeat' split at done
  all_goals cases done
  all_goals rfl

/-- An allowed instruction changes only writable bytes. -/
theorem execute_kept {op : Instruction} {len : Nat} (ok : Allowed p len s op)
    (done : execute op len s = some t) (out : ¬writes p x) : t.mem x = s.mem x := by
  cases op
  case alu op n d a =>
    refine alu_kept (s := { s with pc := s.pc + BitVec.ofNat 64 len }) (fun ne => ?_) done out
    cases op <;> first | exact ok.1.2 | exact absurd rfl ne
  case turn => exact turn_kept (s := { s with pc := s.pc + BitVec.ofNat 64 len }) ok.2 done out
  case neg | inc | dec | double | bts | btr | btc => cases done; exact finish_kept ok.2 out
  case not | mov | xchg => cases done; exact write_kept ok.2 out
  case store | storeHalf => cases done; exact write_kept ok out
  case setcc cc d =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp done
    exact write_kept ok out
  case jcc | cmov | div => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp done; rfl
  case call => cases done; exact store_kept ok out _ _
  case push | invoke => cases done; exact store_kept ok.2 out _ _
  case repStosq | repStosd =>
    exact filled_kept (s := { s with pc := s.pc + BitVec.ofNat 64 len }) (repeat_kept ok out) done
  case repMovsq =>
    unfold execute copied at done
    dsimp only at done
    split at done <;> cases done
    exact repeat_kept ok.2 out
  case bsf | bsr => exact scan_kept (s := { s with pc := s.pc + BitVec.ofNat 64 len }) done
  case tzcnt n d a =>
    obtain ⟨_, done⟩ := Option.ite_none_left_eq_some.mp done
    cases done; rfl
  case xadd n d r =>
    cases done
    split
    · exact write_kept ok.2 out
    · cases d <;> first | rfl | contradiction
  case cmpxchg n d r =>
    cases done
    dsimp only
    split
    · cases d <;> first | rfl | exact store_kept ok.2 out _ _
    · rfl
  case move aligned d a =>
    cases d <;> cases done <;> first | rfl | exact vector_kept ok.2 out rfl
  case real => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp done; rfl
  all_goals cases done; rfl

private theorem user_span {permit : Word → Prop} :
    UserSpan (fun x => Canonical x ∧ permit x) = UserSpan permit := by
  funext a n
  exact congrArg (Span · a n) (funext fun x => propext ⟨And.right, fun h => ⟨h.1, h⟩⟩)

private theorem user_operand {permit : Word → Prop} :
    X86.Operand.permitted (fun x => Canonical x ∧ permit x) = X86.Operand.permitted permit := by
  funext s n a
  cases a <;> simp only [Operand.permitted, user_span]

/-- The first model also checks that the addresses are canonical. -/
private theorem checked_user (h : CheckedStep p s t) : CheckedStep (user p) s t := by
  obtain ⟨op, n, fetch, pos, ex, ok, done, target⟩ := h
  refine ⟨op, n, fetch, pos, user_span.symm ▸ ex, ?_, done, target⟩
  have reads_span : UserSpan (reads p) = UserSpan p.readable := user_span
  have writes_span : UserSpan (writes p) = UserSpan p.writable := user_span
  have reads_operand : X86.Operand.permitted (reads p) = X86.Operand.permitted p.readable :=
    user_operand
  have writes_operand : X86.Operand.permitted (writes p) = X86.Operand.permitted p.writable :=
    user_operand
  cases op <;> simp only [X86.Allowed, X86.Operand.modify, reads_span, writes_span, reads_operand,
    writes_operand] at ok ⊢ <;> exact ok

/-- A step changes only writable bytes. -/
theorem Step.kept (h : Step p s t) (out : ¬writes p x) : t.mem x = s.mem x := by
  rcases h with h | ⟨_, _, _, _, _, _, ok, done, _⟩
  · exact CheckedTrace.frame (.single (checked_user h)) out
  · exact execute_kept ok done out

/-- The memory of a run is frozen. -/
theorem Trace.frozen (h : Trace p s t) : Frozen (user p) s.mem t.mem := by
  intro x out
  induction h with
  | refl => rfl
  | tail _ last ih => exact (last.kept out).trans ih

end BtcLean.Impl.ISA.X86.Wide
