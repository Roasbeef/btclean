import BtcLean.Impl.ISA.LoopProgramPush
import BtcLean.Impl.ISA.X86.LoopWitnessGiven

/-!
  # The cached signature hashes that btcd gets from its caller on x86-64

  btcd passes a nil pointer for a transaction without a witness. For a transaction that spends only
  Taproot outputs, it leaves the hashes for version zero empty. So the theorem about all spends asks
  for the pointer only if NewEngine finds a witness program, and for the hashes of version zero only
  if the program has this version. If the pointer is nil and NewEngine finds a witness
  program, then NewEngine computes the hashes itself. See `HashesLate`.

  Checked claims:
  * The hashes for version zero stay valid while NewEngine runs.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script

/-- NewEngine finds a witness program of the version `ver`. The program is the locking script and
the input script is empty, or the input script is the push of the redeem script of a P2SH output. -/
def Finds (sig pk : List UInt8) (ver : Nat) : Prop :=
  (sig = [] ∧ ∃ program, witnessProgram? pk = some (ver, program)) ∨
    isPayToScriptHash pk = true ∧ ∃ redeem program, sig = pushEncoding redeem ∧
      witnessProgram? redeem = some (ver, program)

/-- What the caller of NewEngine provides for a witness program of the version `ver`. The pointer to
the hashes is an argument. -/
structure HashArguments (p : Permissions) (I : Word → Prop) (m : Memory) (r : Nat → Word)
    (ctx : SpendContext) (ver : Nat) : Prop where
  /-- The caller has computed hashes. -/
  present : r 10 ≠ 0
  /-- Those for version zero belong to the transaction. -/
  hashes : ver = 0 → CachedHashes (Seen p I) m (r 10) ctx.tx.body

/-- The hashes for version zero after NewEngine, which keeps the inputs. Execute can have more
inputs. -/
theorem HashArguments.after {p : Permissions} {I J : Word → Prop} {m heap : Memory}
    {r : Nat → Word} {ctx : SpendContext} (h : HashArguments p I m r ctx 0)
    (same : ∀ x, I x → heap x = m x) (wide : ∀ x, I x → J x) :
    r 10 ≠ 0 ∧ CachedHashes (Seen p J) heap (r 10) ctx.tx.body :=
  ⟨h.present, (h.hashes rfl).now (fun x seen => ⟨seen.1, wide x seen.2⟩) fun x seen =>
    same x seen.2⟩

end BtcLean.Impl.ISA.X86.NewEngine
