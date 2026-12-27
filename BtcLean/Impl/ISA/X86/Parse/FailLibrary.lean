import BtcLean.Impl.ISA.RV64.Parse.FailLibrary
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Parse.FailService

/-!
  # The contract of the functions that build a read failure in Core on x86-64

  The code of the C++ runtime stays outside the proof. The contract gives the
  caller's duties and the effect of three functions. The object of a
  `std::ios_base::failure` has 32 bytes. Its constructor also stores a copy of
  the text, which takes a few requests to the allocator.

  Checked claims:
  * `leads_allocate`, `leads_category`, `leads_describe`: the caller continues
    behind each call.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (TextAt)
open BtcLean.Impl.ISA.RV64.Parse (failRoom)
open BtcLean.Impl.ISA.Symbolic
open CoreSha (Back)
open Chain Wide

variable {p : Permissions}

/-- The stack below the return address that a library function may use. -/
abbrev failStack (s : State) : List (Word × Nat) := [(s.regs 4 - 4096#64, 4096)]

/-- What a caller of each function must establish. RDI is the first argument,
RSI the second and RDX the third. The error code at RDX has a number and the
address of its category. -/
def FailService.needs (H : Heap (UserData p)) (kind : Word) (s : State) : FailService → Prop
  | .allocate => s.regs 7 = 32#64 ∧ ∃ k, H.room s.mem (k + 1)
  | .category => True
  | .describe => Owned (reads p) (writes p) 16 (s.regs 7, 32) ∧
      H.Owned s.mem (s.regs 7) 32 ∧
      (∃ n ≤ 1024, TextAt (user p) (s.regs 6) n s.mem) ∧
      Shown (reads p) 8 (s.regs 2, 16) ∧ H.Owned s.mem (s.regs 2) 16 ∧
      readLE s.mem (s.regs 2) 4 = 1#64 ∧ readLE s.mem (s.regs 2 + 8#64) 8 = kind ∧
      Apart (s.regs 4 - 4096#64, 4096) (s.regs 7, 32) ∧
      Apart (s.regs 4 - 4096#64, 4096) (s.regs 2, 16) ∧
      Apart (s.regs 7, 32) (s.regs 2, 16) ∧ ∃ k, H.room s.mem (k + failRoom)

/-- What each function does. -/
def FailService.effect (H : Heap (UserData p)) (kind : Word) (s t : State) : FailService → Prop
  | .allocate => H.Grant (failStack s) s.mem t.mem 32 (t.regs 0)
  | .category => H.Quiet (failStack s) s.mem t.mem ∧ t.regs 0 = kind
  | .describe => H.Keeps ((s.regs 7, 32) :: failStack s) s.mem t.mem

/-- The contract for the three functions, selected by the program counter. The
address of the category for stream errors is `kind`. -/
def failLibrary (H : Heap (UserData p)) (kind : Word) : Library where
  ready s := ∃ k : FailService, s.pc = k.base ∧ SysVEntry p 4096 s ∧ k.needs H kind s
  reply s t := Back s t ∧ ∀ k : FailService, s.pc = k.base → k.effect H kind s t

variable {lib : Library} {H : Heap (UserData p)} {m : Memory} {r : Nat → Word} {f : Flags}
  {kind fs : Word}

/-- The conditions of the calling convention. -/
theorem sysv_entry (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (pc : Word) : SysVEntry p 4096 ⟨pc, r, f, m, fs⟩ := by
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  refine ⟨?_, ⟨top.read, link⟩, df, low.read, low.write⟩
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
  omega

/-- A call of `__cxa_allocate_exception` for an object of 32 bytes. -/
theorem leads_allocate (cover : lib.Covers (failLibrary H kind))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (size : r 7 = 32#64) (room : ∃ k, H.room m (k + 1)) :
    Leads p lib ⟨11526032#64, r, f, m, fs⟩ (Handed H ⟨11526032#64, r, f, m, fs⟩
      [(r 4 - 4096#64, 4096)]
      fun q heap => H.Grant [(r 4 - 4096#64, 4096)] m heap 32 (q 0) ∧ q 0 ≠ 0#64) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨11526032#64, r, f, m, fs⟩ ⟨.allocate, rfl,
    sysv_entry link df stack top _, size, room⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have grant := effect .allocate rfl
  exact ⟨back, grant.keeps, grant, grant.nonzero⟩

/-- A call of `std::iostream_category()`. -/
theorem leads_category (cover : lib.Covers (failLibrary H kind))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) :
    Leads p lib ⟨11658272#64, r, f, m, fs⟩ (Handed H ⟨11658272#64, r, f, m, fs⟩
      [(r 4 - 4096#64, 4096)]
      fun q heap => H.Quiet [(r 4 - 4096#64, 4096)] m heap ∧ q 0 = kind) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨11658272#64, r, f, m, fs⟩ ⟨.category, rfl,
    sysv_entry link df stack top _, trivial⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have quiet := effect .category rfl
  exact ⟨back, quiet.1.keeps, quiet⟩

/-- A call of the constructor. -/
theorem leads_describe (cover : lib.Covers (failLibrary H kind))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8))
    (needs : FailService.needs H kind ⟨11658400#64, r, f, m, fs⟩ .describe) :
    Leads p lib ⟨11658400#64, r, f, m, fs⟩ (Handed H ⟨11658400#64, r, f, m, fs⟩
      [(r 7, 32), (r 4 - 4096#64, 4096)] fun _ _ => True) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨11658400#64, r, f, m, fs⟩ ⟨.describe, rfl,
    sysv_entry link df stack top _, needs⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  exact ⟨back, effect .describe rfl, trivial⟩

end BtcLean.Impl.ISA.X86.Parse
