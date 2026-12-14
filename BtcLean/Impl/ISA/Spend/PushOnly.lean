import BtcLean.Impl.ISA.Spend.Parse
import BtcLean.Script.Spend.WitnessProgram

/-!
  # Push-only scripts and complete tokenization

  The btcd constructor checks the unlocking script before the
  ordinary parser loop if SIGPUSHONLY is set or if P2SH is enabled
  and the locking script matches its template. The two scans use
  the same token widths, including the length fields of pushes.

  Checked claims:
  * At a successful read the predicate tests only the opcode and
    continues at the first byte past the payload.
  * Every push-only script parses to its end.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script

/-- After a successful read the suffix is push-only exactly when
the opcode is at most OP_16 and the remaining tokens are push-only. -/
theorem isPushOnly_read {bytes : List UInt8} {pos : Nat} {token : Token} {rest : List UInt8}
    (lt : pos < bytes.length)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest)) :
    isPushOnly (bytes.drop pos) = (decide (bytes[pos].toNat ≤ 0x60) && isPushOnly rest) := by
  rw [List.drop_eq_getElem_cons lt, isPushOnly]
  split <;> simp_all

/-- A push-only script has no truncated opcode or operand. -/
theorem parses_of_isPushOnly {bytes : List UInt8} (h : isPushOnly bytes = true) :
    Parses bytes := by
  induction bytes using isPushOnly.induct with
  | case1 => exact parses_nil
  | case2 op tail bad =>
    rw [isPushOnly] at h
    split at h <;> simp_all
  | case3 op tail token rest read ih =>
    refine (parses_cons _ _).mpr ⟨token, rest, read, ih ?_⟩
    rw [isPushOnly] at h
    split at h <;> simp_all

end BtcLean.Impl.ISA.Spend
