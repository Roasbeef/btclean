import BtcLean.Impl.ISA.X86.CheckSigEnter

/-!
  # The prologue of x86-64 EvalChecksig in tapscript

  The helper saves the caller's registers as in the other versions. For
  version three it stores at once whether the signature is empty in the
  result byte and branches on it.

  Checked claims:
  * `enter`: the prologue reaches +153 for a signature with bytes and +288
    for an empty one. It writes only its frame and the result byte.
-/

namespace BtcLean.Impl.ISA.X86.TapCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (Linked Room here entered stackRange Code)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs err out sb se : Word} {e : Bool}

/-- The registers after the prologue of the tapscript path. -/
def live (r : Nat → Word) (err out : Word) : Nat → Word
  | 3 => 3
  | 5 => r 7
  | 12 => r 6
  | 13 => ((r 9).truncate 32).zeroExtend 64
  | 14 => err
  | _ => out

/-- The prologue of the tapscript path. -/
theorem enter (code : Linked p m) (room : Room p sp) (top : r 4 = sp + 184#64)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 (fs + 40#64) 8)
    (kind : readLE m (sp + 200#64) 4 = 3)
    (errArg : readLE m (sp + 208#64) 8 = err) (outArg : readLE m (sp + 216#64) 8 = out)
    (s0 : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 (r 7) 8)
    (s8 : DisjointRead (sp - BitVec.ofNat 64 65536) 65720 (r 7 + 8#64) 8)
    (sr0 : UserSpan p.readable (r 7) 8) (sr8 : UserSpan p.readable (r 7 + 8#64) 8)
    (first : readLE m (r 7) 8 = sb) (last : readLE m (r 7 + 8#64) 8 = se)
    (empty : (se == sb) = e) (ow : UserSpan p.writable out 1) :
    CheckedArrives p ⟨here + 0, r, f, m, fs⟩ (fun t =>
      t.pc = (if e then here + 288 else here + 153) ∧ t.fsBase = fs ∧
      t.mem = storeLE 1 (entered m sp fs r) out (if e then 0 else 1) ∧ t.regs 4 = sp ∧
      t.regs 8 = r 8 ∧ t.regs 2 = se ∧ t.regs 6 = sb ∧
      ∀ j ∈ calleeSaved, t.regs j = live r err out j) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  x86_walk code ex room [top, kind, errArg, outArg, StackReads.foreign away,
    StackReads.foreignTop away, StackReads.foreign s0, StackReads.foreignTop s0,
    StackReads.foreign s8, StackReads.foreignTop s8, first, last, empty]
  cases e
  · simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      calleeSaved_all.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      calleeSaved_all.mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end BtcLean.Impl.ISA.X86.TapCheckSig
