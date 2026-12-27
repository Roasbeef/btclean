import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.X86.Block

/-!
  # Long-mode permissions for linked code

  Use the low canonical half common to four- and five-level paging.
  The model assumes flat ordinary user memory, alignment checking and
  CET disabled, and SSE enabled. Aligned SSE transfers still require
  sixteen-byte alignment. Other data may be unaligned. A decoded load
  or store requires permission for every byte it touches. An indirect
  return must also point into the low canonical half.

  Checked claims:
  * The exact decoded instruction fits in the executable mapping.
  * Each checked step has the ordinary machine effect and preserves
    every byte outside its writable region.
  * Every finite checked return is a finite return in the original
    model and preserves the caller's non-writable bytes.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

/-- All bytes of an access are canonical user addresses with the
specified permission. -/
def UserSpan (permit : Word → Prop) (a : Word) (n : Nat) : Prop :=
  Span (fun x => x.toNat < 2 ^ 47 ∧ permit x) a n

/-- A subrange inherits the permissions of its enclosing access. -/
theorem UserSpan.field {permit : Word → Prop} {a : Word} {n : Nat}
    (h : UserSpan permit a n) (off count : Nat) (fits : off + count ≤ n) :
    UserSpan permit (a + BitVec.ofNat 64 off) count :=
  Span.field h off count fits

/-- Every store confined to a user span leaves unowned bytes unchanged. -/
theorem UserSpan.store {permit : Word → Prop} {a x : Word} {n : Nat}
    (h : UserSpan permit a n) (out : ¬permit x) (m : Memory) (v : Word) :
    storeLE n m a v x = m x :=
  Span.store_outside h (fun hx => out hx.2) m v

/-- A memory operand uses the supplied width at its effective address.
RIP-relative addressing starts at the end of the instruction. -/
def Operand.permitted (permit : Word → Prop) (s : State) (n : Nat) : Operand → Prop
  | .reg _ | .imm _ => True
  | .rip d => UserSpan permit (s.pc + d) n
  | .mem f b i k d => UserSpan permit (addressOf s f b i k d) n

/-- Both sides of a read-modify-write operand require access. -/
def Operand.modify (p : Permissions) (s : State) (n : Nat) (d : Operand) : Prop :=
  d.permitted p.readable s n ∧ d.permitted p.writable s n

/-- Permissions for each explicit and implicit memory operand. A CMOV
memory source is checked even when the destination will be unchanged.
LEA only computes an address. -/
def Allowed (p : Permissions) (s : State) (n : Nat) (op : Instruction) : Prop :=
  let fall := { s with pc := s.pc + BitVec.ofNat 64 n }
  let width := fun w : Bool => if w then 8 else 4
  match op with
  | .nop | .endbr64 | .clearXmm .. | .movq .. | .punpcklqdq ..
  | .orByte .. | .bor .. | .borImm .. | .lea .. | .btReg .. | .shrOne32 .. | .shlCl .. | .cmova32 ..
  | .shrCl .. | .andByte4 ..
  | .imulR12d ..
  | .testWord .. | .bt .. | .jcc .. | .jmp .. | .jmpReg .. | .imul .. | .testRegMask .. => True
  | .shrEcx3 | .shrEdx19 | .shrDl7 | .notEdx | .sbb .. | .notReg _ => True
  | .sbb32 .. | .shr32 .. | .shl32 .. | .not32 _ | .cmov32 .. => True
  | .movdqaReg .. | .shufpdOne .. | .rolCl _ | .shl32Cl _ | .btReg32 .. => True
  | .repMovsq => UserSpan p.readable (s.regs 6) (8 * (s.regs 1).toNat) ∧
      UserSpan p.writable (s.regs 7) (8 * (s.regs 1).toNat)
  | .repStosq => UserSpan p.writable (s.regs 7) (8 * (s.regs 1).toNat)
  | .repStosd => UserSpan p.writable (s.regs 7) (4 * (s.regs 1).toNat)
  | .mov w d a => a.permitted p.readable fall (width w) ∧ d.permitted p.writable fall (width w)
  | .jmpMem a => a.permitted p.readable fall 8
  | .storeWord d _ | .storeImmWord d _ => d.permitted p.writable fall 2
  | .cmpWord a _ => a.permitted p.readable fall 2
  | .lockByte _ d _ | .addImmByte d _ => d.modify p fall 1
  | .borStore w d _ => d.modify p fall (width w)
  | .setcc _ d | .storeByte d _ | .storeImmByte d _ => d.permitted p.writable fall 1
  | .movdqu _ a => a.permitted p.readable fall 16
  | .movdqaStack _ disp =>
    (s.regs 4 + disp).toNat % 16 = 0 ∧ UserSpan p.readable (s.regs 4 + disp) 16
  | .movdqaFrame _ disp =>
    (s.regs 5 + disp).toNat % 16 = 0 ∧ UserSpan p.readable (s.regs 5 + disp) 16
  | .movdqaRip _ disp =>
    (fall.pc + disp).toNat % 16 = 0 ∧ UserSpan p.readable (fall.pc + disp) 16
  | .movups d _ | .movaps d _ => d.permitted p.writable fall 16
  | .movqStore d _ | .movhps d _ => d.permitted p.writable fall 8
  | .imulImm w _ a _ => a.permitted p.readable fall (width w)
  | .callSlot disp =>
    UserSpan p.readable (s.regs 0 + disp) 8 ∧ UserSpan p.writable (s.regs 4 - 8) 8
  | .callTable =>
    UserSpan p.readable (s.regs 0) 8 ∧ UserSpan p.writable (s.regs 4 - 8) 8
  | .pushRbx disp =>
    UserSpan p.readable (s.regs 3 + disp) 8 ∧ UserSpan p.writable (s.regs 4 - 8) 8
  | .pushFrame disp =>
    UserSpan p.readable (s.regs 5 + disp) 8 ∧ UserSpan p.writable (s.regs 4 - 8) 8
  | .movqStack _ d => UserSpan p.writable (s.regs 4 + d) 8
  | .push _ | .pushImm _ | .call _ | .callRcx | .callReg _ => UserSpan p.writable (s.regs 4 - 8) 8
  | .pop _ | .ret => UserSpan p.readable (s.regs 4) 8
  | .movzx k _ a => a.permitted p.readable fall k
  | .movsxd _ a => a.permitted p.readable fall 4
  | .cmpByte a _ | .cmpByteReg a _ | .cmpRegByte _ a | .testByte a _ | .testMask a _ =>
    a.permitted p.readable fall 1
  | .cmov _ _ a => a.permitted p.readable fall 8
  | .test w a b | .cmp w a b =>
    a.permitted p.readable fall (width w) ∧ b.permitted p.readable fall (width w)
  | .add w d a | .sub w d a | .xor w d a | .band w d a =>
    a.permitted p.readable fall (width w) ∧ d.modify p fall (width w)
  | .neg w d | .inc w d | .dec w d => d.modify p fall (width w)
  | .shl d _ | .shr d _ | .sar d _ => d.modify p fall 8

/-- A successful fetch, permitted data accesses and a canonical
successor PC certify one machine step. -/
def CheckedStep (p : Permissions) (s t : State) : Prop :=
  ∃ op n, firstDecode (parcels s.mem s.pc) 15 = some (op, n) ∧
    0 < n ∧ UserSpan p.executable s.pc n ∧ Allowed p s n op ∧
    execute op n s = some t ∧ t.pc.toNat < 2 ^ 47

/-- A finite execution that checks permissions and control transfers. -/
abbrev CheckedTrace (p : Permissions) := Relation.ReflTransGen (CheckedStep p)

/-- The final checked step retires a one-byte near return. -/
def Returns (p : Permissions) (s : State) (post : State → Prop) : Prop :=
  ∃ before after, CheckedTrace p s before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep p before after ∧ post after

variable {p : Permissions} {s t : State} {post : State → Prop} {x : Word}

/-- Checking the executable image once covers every byte consumed by
a successful in-bounds decode. -/
theorem checked_of_decodeAt {base : Word} {code : Array (BitVec 8)}
    {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
    {off n : Nat} {op : Instruction}
    (mapped : Mapped base code m) (ex : UserSpan p.executable base code.size)
    (dec : decodeAt code off = some (op, n))
    (allowed : Allowed p ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ n op)
    (done : execute op n ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ = some t)
    (target : t.pc.toNat < 2 ^ 47) :
    CheckedStep p ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ t :=
  ⟨op, n, fetch_of_decodeAt mapped dec, (decodeAt_first dec).1,
    ex.field off n (decodeAt_first dec).2.2.1, allowed, done, target⟩

/-- A checked step is also an ordinary linked machine step. -/
theorem CheckedStep.step_eq (h : CheckedStep p s t) : step s = some t := by
  obtain ⟨op, n, fetch, _, _, _, done, _⟩ := h
  simp only [step, fetch]
  exact done

/-- A checked instruction starts at a canonical user PC. -/
theorem CheckedStep.pc (h : CheckedStep p s t) : s.pc.toNat < 2 ^ 47 := by
  obtain ⟨_, _, _, len, ex, _⟩ := h
  simpa using (ex.2 0 len).1

/-- Every checked return path starts with a checked instruction,
including a function consisting only of RET. -/
theorem Returns.pc (h : Returns p s post) : s.pc.toNat < 2 ^ 47 := by
  obtain ⟨before, _, path, _, last, _⟩ := h
  cases Relation.ReflTransGen.cases_head path with
  | inl eq => exact eq.symm ▸ last.pc
  | inr more =>
    obtain ⟨_, first, _⟩ := more
    exact first.pc

/-- A checked prefix ending at the start of a return path composes with it. -/
theorem Returns.prepend (h : CheckedTrace p s t) (tail : Returns p t post) :
    Returns p s post := by
  obtain ⟨before, after, path, ok⟩ := tail
  exact ⟨before, after, h.trans path, ok⟩

private theorem write_frame {w : Bool} {d : Operand} {v : Word}
    (out : ¬p.writable x) (eq : write s w d v = some t) {f : Flags}
    (perm : d.permitted p.writable { s with flags := f } (if w then 8 else 4)) :
    t.mem x = s.mem x := by
  cases d <;> simp only [write, Operand.permitted, Option.some.injEq] at eq perm
  all_goals first | contradiction | subst t
  all_goals first | rfl | exact UserSpan.store perm out _ _

private theorem execute_frame {op : Instruction} {n : Nat}
    (allowed : Allowed p s n op) (done : execute op n s = some t) (out : ¬p.writable x) :
    t.mem x = s.mem x := by
  cases op <;> simp only [Allowed, Operand.modify] at allowed
  case mov =>
    simp only [execute] at done
    have keep := write_frame out done allowed.2
    exact keep
  case add | sub | xor | band =>
    simp only [execute] at done
    have keep := write_frame out done allowed.2.2
    exact keep
  case neg | dec | inc | shl | shr | sar =>
    simp only [execute] at done
    have keep := write_frame out done allowed.2
    exact keep
  case setcc cc d =>
    cases bit : s.flags.test cc <;> cases d <;>
      simp only [execute, bit, Option.some.injEq] at done
    all_goals first | contradiction | subst t
    all_goals first | rfl | exact UserSpan.store allowed out _ _
  case storeWord d _ | storeByte d _ | storeImmByte d _ | storeImmWord d _ | movqStore d _
      | movhps d _ =>
    cases d <;> simp only [execute, Option.some.injEq] at done
    all_goals first | contradiction | subst t
    exact UserSpan.store allowed out _ _
  case lockByte _ d _ | addImmByte d _ | borStore _ d _ =>
    cases d <;> simp only [execute, Option.some.injEq] at done
    all_goals first | contradiction | subst t
    exact UserSpan.store allowed.2 out _ _
  case movups d _ | movaps d _ =>
    cases d <;> simp only [execute, Option.some.injEq] at done
    all_goals first | contradiction | subst t | (split at done <;> cases done)
    simp only [Operand.permitted] at allowed
    have lo := allowed.field 0 8 (by decide)
    change UserSpan _ (_ + (0 : Word)) 8 at lo
    rw [show ∀ w : Word, w + 0 = w from fun _ => BitVec.add_zero _] at lo
    exact ((allowed.field 8 8 (by decide)).store out _ _).trans (lo.store out _ _)
  case repMovsq =>
    simp only [execute] at done
    split at done
    · cases done
      apply ite_eq_right
      intro inside
      have h := (allowed.2.2 _ inside).2
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h
      exact out h
    contradiction
  case repStosq =>
    simp only [execute] at done
    split at done
    · cases done
      change repeatWord s.mem (s.regs 7) (s.regs 1).toNat (s.regs 0) x = s.mem x
      apply ite_eq_right
      intro inside
      have h := (allowed.2 _ inside).2
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h
      exact out h
    contradiction
  case repStosd =>
    simp only [execute] at done
    split at done
    · cases done
      change repeatDword s.mem (s.regs 7) (s.regs 1).toNat (s.regs 0) x = s.mem x
      apply ite_eq_right
      intro inside
      have h := (allowed.2 _ inside).2
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h
      exact out h
    contradiction
  case pushFrame | pushRbx | callTable | callSlot =>
    simp only [execute, Option.some.injEq] at done
    subst t
    exact allowed.2.store out _ _
  case push | pushImm | call | callRcx | callReg | movqStack =>
    simp only [execute, Option.some.injEq] at done
    subst t
    exact allowed.store out _ _
  case jmpMem a | cmpWord a _ | movdqu _ a | movzx _ _ a | lea _ _ a | testMask a _ =>
    cases a <;> simp only [execute, write, Option.some.injEq] at done <;>
      first | contradiction | subst t; rfl
  all_goals
    simp only [execute, write, bind, Option.bind, pure] at done
    repeat' (split at done <;> simp only [Option.some.injEq, reduceCtorEq] at done)
    all_goals first | contradiction | cases done; rfl

/-- Every checked trace preserves all non-writable caller bytes. -/
theorem CheckedTrace.frame (h : CheckedTrace p s t) (out : ¬p.writable x) :
    t.mem x = s.mem x := by
  induction h with
  | refl => rfl
  | tail _ last ih =>
    obtain ⟨_, _, _, _, _, allowed, done, _⟩ := last
    exact (execute_frame allowed done out).trans ih

/-- Every checked trace is also a finite trace of the original machine. -/
theorem CheckedTrace.reaches (h : CheckedTrace p s t) : Reaches s t := by
  induction h with
  | refl => exact .refl
  | tail _ last ih => exact ih.tail last.step_eq

/-- Every checked return establishes the same functional postcondition. -/
theorem Returns.finishes (h : Returns p s post) : Finishes s post := by
  obtain ⟨before, after, path, ret, last, ok⟩ := h
  exact ⟨before, after, path.reaches, ret, last.step_eq, ok⟩

/-- A checked function leaves every caller byte outside its writable
region unchanged when it returns. -/
theorem Returns.frame (h : Returns p s post) :
    Returns p s (fun t => post t ∧ ∀ a, ¬p.writable a → t.mem a = s.mem a) := by
  obtain ⟨before, after, path, ret, last, ok⟩ := h
  exact ⟨before, after, path, ret, last, ok, fun _ out => CheckedTrace.frame (path.tail last) out⟩

end BtcLean.Impl.ISA.X86
