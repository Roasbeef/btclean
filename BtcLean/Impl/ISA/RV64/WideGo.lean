import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # Calls of Go functions on the wide RV64 machine

  A Go function saves no register for its caller. Only the stack pointer and
  the goroutine in register 27 have their old values after a call. At its
  entry a function compares the stack pointer with a bound in the goroutine
  and grows the stack if there is not enough of it. The proofs assume enough
  stack from the start.

  Checked claims:
  * A run to a return composes with the rest of the caller.
  * A jump to the link register with the old stack pointer and the old
    goroutine is a return.
  * With enough stack, the check at the entry of a function succeeds.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory State put readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The Go function entered in `s` has returned. It changed at most the ranges
`rs`, and `out` holds of the registers and the memory. -/
structure GoReturned (s : State) (rs : List (Word × Nat)) (out : (Nat → Word) → Memory → Prop)
    (t : State) : Prop where
  /-- The caller continues. -/
  pc : t.pc = s.regs 1
  /-- The stack pointer is the same. -/
  top : t.regs 2 = s.regs 2
  /-- The goroutine is the same. -/
  routine : t.regs 27 = s.regs 27
  /-- The memory that may differ. -/
  changes : Changes rs s.mem t.mem
  /-- The result. -/
  out : out t.regs t.mem

variable {p : Permissions} {lib : Library} {post : State → Prop} {m heap start : Memory}
  {pc x : Word} {r q : Nat → Word} {rs : List (Word × Nat)} {out : (Nat → Word) → Memory → Prop}
  {n k : Nat}

/-- A called Go function and the rest of its caller. -/
theorem leads_go_after (h : Leads p lib ⟨pc, r, m⟩ (GoReturned ⟨pc, r, m⟩ rs out))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (k : ∀ q heap, q 2 = r 2 → Keeps [27] q r → Changes rs m heap → out q heap →
      Frozen p m heap → Leads p lib ⟨r 1, q, heap⟩ post) : Leads p lib ⟨pc, r, m⟩ post := by
  refine (h.frozen keep).bind fun t both => ?_
  obtain ⟨⟨at_, top, routine, changes, out⟩, same⟩ := both
  obtain ⟨_, q, heap⟩ := t
  subst at_
  exact k q heap top (List.forall_mem_singleton.mpr routine) changes out same

/-- A return through the link register. -/
theorem leads_go_back (link : (r 1).toNat % 2 = 0) (at_ : x = r 1) (top : q 2 = r 2)
    (kept : Keeps [27] q r) (changes : Changes rs start heap) (ok : out q heap) :
    Leads p lib ⟨x &&& 18446744073709551614#64, q, heap⟩ (GoReturned ⟨pc, r, start⟩ rs out) := by
  refine .done ⟨?_, top, kept 27 (.head _), changes, ok⟩
  subst at_
  exact Symbolic.even_target _ link

/-- The bound for the stack pointer is at least `n` bytes below it. -/
def Room (m : Memory) (r : Nat → Word) (n : Nat) : Prop :=
  (readLE m (r 27 + 16#64) 8).toNat + n ≤ (r 2).toNat

/-- The check of a function with a small frame succeeds. -/
theorem Room.small (h : Room m r n) (some : 0 < n) :
    (readLE m (r 27 + 16#64) 8).toNat < (r 2).toNat := by
  have : _ + n ≤ _ := h
  omega

/-- The check of a function with a large frame succeeds. It compares the bound
with an address `k` bytes below the stack pointer. -/
theorem Room.large (h : Room m r n) {e : Word} (sum : Nat.beq ((e.toNat + k) % 2 ^ 64) 0 = true)
    (less : k < n) : (readLE m (r 27 + 16#64) 8).toNat < (r 2 + e).toNat := by
  have : _ + n ≤ _ := h
  have sum := Nat.eq_of_beq_eq_true sum
  have := (r 2).isLt
  rw [BitVec.toNat_add]
  omega

/-- A called function has less room. -/
theorem Room.call (h : Room m r n) {e : Word} (top : q 2 = r 2 - e) (routine : q 27 = r 27)
    (same : readLE heap (r 27 + 16#64) 8 = readLE m (r 27 + 16#64) 8) {d : Nat}
    (fits : d + e.toNat ≤ n) : Room heap q d := by
  have h : _ + n ≤ _ := h
  have := (r 2).isLt
  rw [Room, routine, same, top, BitVec.toNat_sub]
  omega

/-- The same with an added negative number. -/
theorem Room.deeper (h : Room m r n) {e : Word} (top : q 2 = r 2 + e) (routine : q 27 = r 27)
    (same : readLE heap (r 27 + 16#64) 8 = readLE m (r 27 + 16#64) 8) {d : Nat}
    (fits : d + (-e).toNat ≤ n) : Room heap q d :=
  h.call (top.trans (by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg])) routine same fits

/-- Close a return of a Go function. What remains is the claim about the
result. -/
macro (name := rvGoReturnTactic) "rv_go_return" : tactic => `(tactic|
  (refine leads_go_back (by assumption) rfl (by simp only [↓readPut, readKnown]) (by rv_keeps)
    (by first | with_reducible assumption | region) ?_
   try simp only [↓readPut, readKnown]))

/-- Settle a condition of a function theorem at a call of a Go function. -/
macro (name := rvGoSideTactic) "rv_go_side" : tactic => `(tactic|
  (try simp only [↓readPut, readKnown]) <;> first
    | with_reducible assumption
    | region
    | (guard_target = Room _ _ _
       exact Room.deeper (by with_reducible assumption)
        (by (try simp only [↓readPut, readKnown]) <;> with_reducible rfl)
        (by (try simp only [↓readPut]) <;> first | rfl | with_reducible assumption)
        (by rv_fact) (by decide))
    | (guard_target = Room _ _ _
       exact Room.call (by with_reducible assumption)
        (by (try simp only [↓readPut]) <;> first | rfl | with_reducible assumption)
        (by (try simp only [↓readPut]) <;> first | rfl | with_reducible assumption)
        (by rv_fact) (by decide))
    | (simp only [↓readPut, readKnown, readMemory]; done)
    | decide
    | with_reducible rfl
    | omega
    | skip)

/-- Call a Go function with the given theorem. The names are those of the new
registers, the new memory, the changes and the result. Conditions of the
theorem that are not settled come first. -/
syntax (name := rvGoCallTactic) "rv_go_call " term " with " ident ident ident rcasesPat : tactic

macro_rules
  | `(tactic| rv_go_call $spec with $q $heap $changes $out) => `(tactic|
    (refine leads_go_after (by apply $spec <;> rv_go_side) (by assumption) ?_
     intro $q $heap top kept $changes out frozen
     try simp only [↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at $changes:ident
     try simp only [↓readPut] at top out
     rv_transport frozen
     simp only [↓readPut, readKnown]
     revert out
     rintro $out))

end BtcLean.Impl.ISA.RV64.Wide
