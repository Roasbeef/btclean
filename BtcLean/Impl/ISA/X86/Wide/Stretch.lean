import BtcLean.Impl.ISA.X86.Served
import BtcLean.Impl.ISA.X86.Wide.Access

/-!
  # Straight stretches of the wide x86-64 machine

  A stretch is a list of decoded instructions that run one after the other.
  It runs through stores and follows plain jumps. It ends at a branch, a call,
  a return, a repeated store or in front of a chosen offset. Its obligations
  are the memory permissions, the conditions under which the model gives the
  instructions an effect, and the rest of the run behind the last one.

  Checked claims:
  * A decoded stretch whose obligations hold leads to the conclusion of the
    run. The rest of the run may assume that no code has changed.
  * A run of the first model with library calls is one of the wide machine.
  * A run changes only writable bytes if the replies of the library do.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)

deriving instance Lean.ToExpr for Operand, Alu, Turn, Lanes, Real, Instruction

/-- A stretch of code with an explicit last instruction. -/
inductive Stretch where
  /-- An instruction followed by the rest of the stretch. -/
  | next (op : Instruction) (len : Nat) (tail : Stretch)
  /-- The last instruction. -/
  | last (op : Instruction) (len : Nat)
  deriving Lean.ToExpr

/-- The offset of the next instruction if it does not depend on the state. -/
def Instruction.after (off len : Nat) : Instruction → Option Nat
  | .jcc .. | .jump _ | .call _ | .invoke _ | .ret | .repStosq | .repStosd | .repMovsq => none
  | .jmp d => some (BitVec.ofNat 64 (off + len) + d).toNat
  | _ => some (off + len)

/-- The instruction at the front of the bytes and its length. -/
def front (bytes : List (BitVec 8)) : Option (Instruction × Nat) :=
  let window := bytes.take 15
  match decode window with
  | some (op, rest) => some (op, window.length - rest.length)
  | none => none

/-- Read the stretch at the offset `off`, where `bytes` are the bytes from
there on. It also ends in front of the offsets `joins` and at a jump to another
function. The fuel bounds the number of instructions. -/
def stretch (code : List (BitVec 8)) (joins : List Nat) :
    Nat → Nat → List (BitVec 8) → Option Stretch
  | 0, _, _ => none
  | fuel + 1, off, bytes =>
    match front bytes with
    | none => none
    | some (op, len) =>
      match op.after off len with
      | none => some (.last op len)
      | some dest =>
        if joins.contains dest || dest != off + len && code.length.ble dest then some (.last op len)
        else (stretch code joins fuel dest
          (if dest = off + len then bytes.drop len else code.drop dest)).map (.next op len)

/-- The result exists and satisfies `k`. -/
def After {α : Type} (r : Option α) (k : α → Prop) : Prop := ∃ t, r = some t ∧ k t

/-- What remains to be shown at the start of a stretch. -/
def Stretch.owes (p : Permissions) (rest : State → Prop) : Stretch → State → Prop
  | .next op len tail, s => Allowed p len s op ∧ After (execute op len s) (tail.owes p rest)
  | .last op len, s =>
    Allowed p len s op ∧ After (execute op len s) fun t => Canonical t.pc ∧ rest t

/-- The code from `s` on, with the replies of the library, leads to `post`. -/
def Leads (p : Permissions) (lib : Library) (s : State) (post : State → Prop) : Prop :=
  ISA.Served (Step p) lib post s

variable {p : Permissions} {lib : Library} {post out : State → Prop} {s t : State}

/-- The run may stop. -/
theorem Leads.done (h : post s) : Leads p lib s post := Served.done h

/-- One step leads to the rest of the run. -/
theorem Leads.step (h : Step p s t) (k : Leads p lib t post) : Leads p lib s post :=
  Served.code (.single h) k

/-- Consecutive runs compose. -/
theorem Leads.bind (h : Leads p lib s post) (k : ∀ t, post t → Leads p lib t out) :
    Leads p lib s out := Served.bind h k

/-- A run establishes every consequence of its conclusion. -/
theorem Leads.mono (h : Leads p lib s post) (k : ∀ t, post t → out t) : Leads p lib s out :=
  Served.mono h k

/-- A library call continues from every reply. -/
theorem Leads.call (ready : lib.ready s) (some : ∃ t, lib.reply s t)
    (k : ∀ t, lib.reply s t → Leads p lib t post) : Leads p lib s post :=
  Served.call ready some k

/-- A run of the first model is a run of the wide machine. -/
theorem Leads.of (h : X86.Served p lib post s) : Leads p lib s post :=
  h (fun s => Leads p lib s post) (fun _ => .done)
    (fun _ _ path => Served.code (Trace.of path)) fun _ => .call

/-- If the replies of the library change only writable bytes, so does the
whole run. -/
theorem Leads.frozen (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (h : Leads p lib s post) : Leads p lib s fun t => post t ∧ Frozen (user p) s.mem t.mem :=
  h (fun s => Leads p lib s fun t => post t ∧ Frozen (user p) s.mem t.mem)
    (fun _ h => .done ⟨h, .refl⟩)
    (fun _ _ path h => Served.code path (h.mono fun _ k => ⟨k.1, (Trace.frozen path).trans k.2⟩))
    fun _ ready some h => .call ready some fun t reply =>
      (h t reply).mono fun _ k => ⟨k.1, (keep _ _ ready reply).trans k.2⟩

/-- A decoded instruction is a front part of the bytes. -/
theorem front_spec {bytes : List (BitVec 8)} {op : Instruction} {len : Nat}
    (h : front bytes = some (op, len)) :
    decode (bytes.take len) = some (op, []) ∧ 0 < len ∧ len ≤ 15 ∧ len ≤ bytes.length := by
  unfold front at h
  dsimp only at h
  split at h
  · rename_i a rest dec
    cases h
    obtain ⟨own, eq, all⟩ := decode_local _ _ _ dec
    have size : own.length = (bytes.take 15).length - rest.length := by
      rw [eq, List.length_append, Nat.add_sub_cancel]
    have le : own.length ≤ (bytes.take 15).length := by
      rw [eq, List.length_append]; omega
    rw [List.length_take] at le
    have same : bytes.take own.length = own := by
      have := congrArg (List.take own.length) eq
      rwa [List.take_take, Nat.min_eq_left (by omega), List.take_left] at this
    have pos : 0 < own.length := by
      rcases own with _ | ⟨x, own⟩
      · cases all []
      · exact Nat.succ_pos _
    rw [← size, same]
    have dec := all []
    rw [List.append_nil] at dec
    exact ⟨dec, pos, by omega, by omega⟩
  · cases h

private theorem write_pc {n : Nat} {d : Operand} {v : BitVec n} : (write s n d v).pc = s.pc := by
  cases d <;> rfl

private theorem finish_pc {n : Nat} {d : Operand} {v : BitVec n} {f : Flags} :
    (finish s n d v f).pc = s.pc := write_pc

private theorem alu_pc {n : Nat} {d : Operand} {v w : BitVec n} {op : Alu}
    (done : alu s n d v w op = some t) : t.pc = s.pc := by
  cases op
  case cmp => cases done; rfl
  case adc | sbb =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp done
    exact finish_pc
  all_goals cases done; exact finish_pc

private theorem turn_pc {n k : Nat} {d : Operand} {v : BitVec n} {op : Turn}
    (done : turn s n d v k op = some t) : t.pc = s.pc := by
  cases op
  case rcl | rcr =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp done
    exact finish_pc
  all_goals cases done; exact finish_pc

private theorem scan_pc {n i k : Nat} {v : BitVec n} (done : scan s n i v k = some t) :
    t.pc = s.pc := by
  unfold scan at done
  repeat' split at done
  all_goals cases done
  all_goals rfl

/-- The address behind an instruction with a fixed successor. -/
theorem execute_pc {op : Instruction} {base : Word} {off len dest : Nat}
    (done : execute op len s = some t) (after : op.after off len = some dest)
    (at_ : s.pc = base + BitVec.ofNat 64 off) : t.pc = base + BitVec.ofNat 64 dest := by
  have plain : s.pc + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
    rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]
  cases op
  case jcc | jump | call | invoke | ret | repStosq | repStosd | repMovsq => cases after
  case jmp d =>
    cases after
    cases done
    change s.pc + BitVec.ofNat 64 len + d = _
    rw [plain, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
  all_goals
    cases after
    refine Eq.trans ?_ plain
  case alu => exact alu_pc (s := { s with pc := s.pc + BitVec.ofNat 64 len }) done
  case turn => exact turn_pc (s := { s with pc := s.pc + BitVec.ofNat 64 len }) done
  case bsf | bsr => exact scan_pc (s := { s with pc := s.pc + BitVec.ofNat 64 len }) done
  case neg | inc | dec | double | bts | btr | btc => cases done; exact finish_pc
  case not | mov | store | storeHalf => cases done; exact write_pc
  case xchg => cases done; exact write_pc.trans write_pc
  case xadd =>
    cases done
    split
    · exact finish_pc.trans write_pc
    · exact finish_pc.trans write_pc
  case cmpxchg => cases done; split <;> exact write_pc
  case setcc => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp done; exact write_pc
  case cmov | real | div => obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp done; rfl
  case tzcnt n d a =>
    obtain ⟨_, done⟩ := Option.ite_none_left_eq_some.mp done
    cases done; rfl
  case move aligned d a => cases d <;> cases done <;> rfl
  all_goals cases done; rfl

variable {base : Word} {code : Array (BitVec 8)} {m : Memory} {r : Nat → Word} {f : Flags}
  {fs : Word}

private theorem step_of_front {off len : Nat} {op : Instruction} (mapped : Mapped base code m)
    (ex : Span (fun x => Canonical x ∧ p.executable x) base code.size)
    (dec : front (code.toList.drop off) = some (op, len))
    (ok : Allowed p len ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ op)
    (done : execute op len ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ = some t)
    (target : Canonical t.pc) : Step p ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ t := by
  obtain ⟨one, pos, short, size⟩ := front_spec dec
  have bound : off + len ≤ code.size := by
    rw [List.length_drop, Array.length_toList] at size; omega
  refine .inr ⟨op, len, ?_, pos, short, ex.field off len bound, ok, done, target⟩
  rw [parcels_eq_slice mapped bound]
  exact one

/-- A stretch starts inside the function. -/
theorem stretch_bound {joins : List Nat} {fuel off : Nat} {bytes : List (BitVec 8)} {b : Stretch}
    (h : stretch code.toList joins fuel off bytes = some b) : 0 < bytes.length := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    rw [stretch] at h
    split at h
    · contradiction
    · rename_i dec
      have := front_spec dec
      omega

/-- A stretch whose obligations hold leads to the conclusion. -/
theorem leads_stretch (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat)
    (b : Stretch) (decoded : stretch code.toList joins fuel off (code.toList.drop off) = some b)
    (ex : Span (fun x => Canonical x ∧ p.executable x) base code.size)
    (ok : b.owes p (fun s => Frozen (user p) m s.mem → Leads p lib s post)
      ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩) :
    Leads p lib ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post := by
  suffices ∀ start, Frozen (user p) start m →
      b.owes p (fun s => Frozen (user p) start s.mem → Leads p lib s post)
        ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ →
      Leads p lib ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post from this m .refl ok
  clear ok
  intro start since ok
  induction fuel generalizing off b r m f fs with
  | zero => contradiction
  | succ k ih =>
    rw [stretch] at decoded
    cases h : front (code.toList.drop off) with
    | none => simp only [h] at decoded; contradiction
    | some pair =>
      obtain ⟨op, len⟩ := pair
      simp only [h] at decoded
      have finish (ok : (Stretch.last op len).owes p (fun s => Frozen (user p) start s.mem →
          Leads p lib s post) ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩) :
          Leads p lib ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post := by
        obtain ⟨allowed, t, done, target, rest⟩ := ok
        have one := step_of_front mapped ex h allowed done target
        exact .step one (rest (since.trans (Trace.frozen (.single one))))
      cases next : op.after off len with
      | none =>
        simp only [next] at decoded
        cases Option.some.inj decoded
        exact finish ok
      | some dest =>
        simp only [next] at decoded
        split at decoded
        · cases Option.some.inj decoded
          exact finish ok
        · obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.mp decoded
          have same : (if dest = off + len then (code.toList.drop off).drop len
              else code.toList.drop dest) = code.toList.drop dest := by
            split
            · rw [List.drop_drop, ‹dest = off + len›]
            · rfl
          rw [same] at rest
          obtain ⟨allowed, ⟨pc, q, g, heap, seg⟩, done, ok⟩ := ok
          have at_ := execute_pc done next rfl
          change pc = _ at at_
          subst at_
          have inside : dest < code.size := by
            have := stretch_bound rest
            rw [List.length_drop, Array.length_toList] at this
            omega
          have one := step_of_front mapped ex h allowed done (ex.2 dest inside).1
          have kept := Trace.frozen (.single one)
          refine .step one (ih ?_ _ _ rest (since.trans kept) ok)
          intro i lt
          exact (kept _ ((user p).protectedCode _ (ex.2 i lt))).trans (mapped i lt)

end BtcLean.Impl.ISA.X86.Wide
