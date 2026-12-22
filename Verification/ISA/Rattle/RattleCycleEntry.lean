import RattleCycleBase
import RattleArithmetic

/-!
  # Ordinary entry registers

  A long-mode register image witnesses the instruction-cycle premises.
  As in Rattle's user configuration, protection and paging are active,
  CS and SS name flat ring-three segments, and debug state is clear.
  We use the btclean GPRs and direction flag. The arithmetic flags
  remain arbitrary. No hardware reset or loader is modeled here.

  Checked claims:
  * These registers satisfy Rattle's consistency check and all ordinary controls.
  * Each entry state with unknown flags and a user PC has matching registers.
  * A user-space FS base survives construction unchanged.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- A ring-three register file in long mode. CR4 enables PAE and SSE.
EFER enables long mode, and CR0 enables protected mode and paging.
Unmapped auxiliary processor state is initially clear. -/
def entryRegs (s : State) (flags : _root_.X86.Flags) : Regs :=
  let data := Segment.null ring0
  let fs := if s.fsBase.toNat < 2 ^ 47 then s.fsBase else 0
  { gpr := .ofFn fun g => if g.number < 16 then s.regs g.number else 0
    rip := s.pc, flags := { flags with df := s.directionFlag }, systemFlags := .ofBits 0x202
    cs := .flatCode64 (.ofBits 0x33) ring3, ss := .flatData (.ofBits 0x2B) ring3
    es := data, ds := data, fs := { data with base := fs }, gs := data
    vec := .const 0, mask := .const 0, x87 := .initial, mxcsr := .initial, tiles := .initial
    pkru := 0, ssp := 0, cpl := ring3, hidden := .initial, debug := .initial
    cr0 := .ofBits 0x80050033, cr2 := 0, cr3 := .ofBits 0x1000, cr4 := .ofBits 0x620
    cr8 := 0, xcr0 := (Xcr0.ofBits 1).get rfl, xss := 0, xfd := 0, xfdErr := 0
    efer := .known 0x500, pat := 0x0007040600070406, pkrs := 0
    ldtr := .empty (.null ring0), tr := ⟨.empty (.null ring0), .b32⟩
    gdtr := ⟨0xFFFFFE0000001000, 0x37⟩, idtr := ⟨0xFFFFFE0000000000, 0xFFF⟩
    star := .ofBits 0, lstar := 0, cstar := 0, fmask := 0, kernelGsBase := 0
    sysenter := ⟨.null ring0, 0, 0, 0⟩, tscAux := 0, tscAdjust := 0
    pasid := 0, userMsrCtl := 0, cet := .initial, fred := .initial, uintr := .initial
    virt := .initial }

variable {s : State} (flags : _root_.X86.Flags)

/-- The constructed registers meet the preconditions for an ordinary instruction cycle. -/
theorem entry_ordinary (s : State) : Ordinary (entryRegs s flags) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A valid low user-space FS base is unchanged in the constructed registers. -/
theorem entry_fs (user : s.fsBase.toNat < 2 ^ 47) : (entryRegs s flags).fs.base = s.fsBase :=
  ite_eq_left user

/-- Every user entry with unknown arithmetic flags admits matching ordinary
registers with a consistent mode, canonical RIP and the same direction flag. -/
theorem ordinary_entry (unknown : s.flags = .unknown) (user : s.pc.toNat < 2 ^ 47) :
    let r := entryRegs s flags
    Ordinary r ∧ r.consistent = true ∧ Segmentation.canonical r r.rip = true ∧
      r.rip = s.pc ∧ SameGprs s r ∧ SameFlags s.flags r.flags ∧ r.flags.df = s.directionFlag := by
  refine ⟨entry_ordinary flags s, rfl, canonical_user _ _ user, rfl, ?_, ?_, rfl⟩
  · exact fun _ low => ite_eq_left low
  · rw [unknown]
    apply unknown_flags

#assert_axioms entry_ordinary
#assert_axioms entry_fs
#assert_axioms ordinary_entry

end BtcLean.Impl.ISA.X86.Rattle
