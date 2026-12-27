import BtcLean.Impl.ISA.X86.Reflect.Stretch
import BtcLean.Impl.ISA.X86.Wide.Call

/-!
  # The return at the end of a checked run on x86-64

  Checked claims:

  * a return instruction pops the return address
  * the function has returned to its caller if the stack pointer and the kept
    registers have their old values
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Wide (reads user Canonical Forward Returned)

/-- The described registers have the values of the caller. Base `100 + i` is the value of
the register `i` at the entry. The register 48 has the direction flag. -/
def Snapshot.keeps (s : Snapshot) (l : List Nat) : Bool :=
  (48 :: l).all fun i => i.blt 49 && !i.beq 4 && (s.reg i).fits (.whole (.addr (100 + i) 0))

variable {G : Setting} {A : Assignment} {p : Permissions} {lib : Library} {s : Snapshot}
  {u v : State} {l : List Nat} {rs : List (Word × Nat)} {b off : Nat}
  {out : (Nat → Word) → Memory → Prop}

/-- A return instruction pops the return address. -/
theorem Setting.back (fits : G.Fits A p u.mem) (held : s.Holds G.table A G.shapes u)
    (next : fetch G.code s.pc = some (.ret, 1)) (stack : Span (reads p) (u.regs 4) 8)
    (link : Canonical (readLE u.mem (u.regs 4) 8)) :
    Wide.Leads p lib u fun v => v = { u with
      pc := readLE u.mem (u.regs 4) 8, regs := put u.regs 4 (u.regs 4 + 8) } := by
  obtain ⟨fetched, pos, short, start, finish⟩ := fetch_holds fits.loaded.mapped next
  have span := loaded_span fits.loaded start finish
  rw [← held.pc] at fetched span
  exact .step (.inr ⟨.ret, 1, fetched, pos, short, span, stack, rfl, link⟩) (.done rfl)

/-- The function entered in `u` returns from the state `v` in front of its last
instruction. -/
theorem Setting.returned (fits : G.Fits A p v.mem) (held : s.Holds G.table A G.shapes v)
    (next : fetch G.code s.pc = some (.ret, 1))
    (top : (s.reg 4).fits (.whole (.addr b off)) = true)
    (stack : A.base b + BitVec.ofNat 64 off = u.regs 4) (kept : s.keeps l = true)
    (caller : ∀ i < 49, A.base (100 + i) = u.regs i) (tls : A.base 1 = u.fsBase)
    (forward : Forward u.regs) (slot : Span (reads p) (u.regs 4) 8)
    (link : Canonical (readLE u.mem (u.regs 4) 8)) (changes : Changes rs u.mem v.mem)
    (clear : Clear rs (u.regs 4) 8) (ok : out (put v.regs 4 (u.regs 4 + 8)) v.mem) :
    Wide.Leads p lib v (Returned l u rs out) := by
  have at_ : v.regs 4 = u.regs 4 := (Cell.fits_holds top (held.regs 4)).trans stack
  have same := changes.read clear
  have old {i : Nat} (mem : i ∈ 48 :: l) : i ≠ 4 ∧ v.regs i = u.regs i := by
    have h := List.all_eq_true.mp kept i mem
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
    refine ⟨fun eq => ?_, ?_⟩
    · rw [eq] at h
      exact absurd h.1.2 (by decide)
    · exact ((Cell.fits_holds h.2 (held.regs i)).trans (BitVec.add_zero _)).trans
        (caller i h.1.1)
  refine (Setting.back fits held next (by rw [at_]; exact slot)
    (by rw [at_, same]; exact link)).mono fun w eq => ?_
  subst eq
  refine ⟨?_, ?_, fun j mem => ?_, held.segment.trans tls, ?_, changes, ?_⟩
  · exact (congrArg (readLE v.mem · 8) at_).trans same
  · change put v.regs 4 (v.regs 4 + 8#64) 4 = _
    rw [Wide.put_hit, at_]
  · obtain ⟨ne, eq⟩ := old (List.mem_cons_of_mem 48 mem)
    exact (ite_eq_right ne).trans eq
  · obtain ⟨ne, eq⟩ := old (List.mem_cons_self ..)
    change (put v.regs 4 (v.regs 4 + 8) 48).getLsbD 0 = false
    rw [put_apply, ite_eq_right ne, eq]
    exact forward
  · dsimp only
    rw [at_]
    exact ok

end BtcLean.Impl.ISA.X86.Reflect
