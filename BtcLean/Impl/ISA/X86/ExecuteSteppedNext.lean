import BtcLean.Impl.ISA.X86.ExecuteLoopEnv
import BtcLean.Impl.ISA.X86.ExecutePushAgain
import BtcLean.Impl.ISA.X86.ExecuteStepped
import BtcLean.Impl.ISA.X86.GoBlocks

/-!
  # From one opcode to the next on x86-64

  Checked claims:
  * If the script has more bytes and the stack has at most 1000 items, the
    loop calls Step again at the next opcode.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live J : Word → Prop} {m : Memory}
  {old fs vm pair main bp ra g data index capacity ordinal count : Word} {bytes : List UInt8}
  {pos cap d : Nat} {t : State}

/-- The state after an opcode refers to another memory only for the live
bytes. -/
theorem Stepped.rebase
    (at_ : Stepped live m old fs vm main bp ra g data index bytes pos cap d ordinal count t) :
    Stepped J t.mem old fs vm main bp ra g data index bytes pos cap d ordinal count t :=
  { at_ with kept := fun _ _ _ _ => rfl }

/-- The loop calls Step at the next opcode. -/
theorem Stepped.next (env : LoopEnv p live m old g vm pair main)
    (at_ : Stepped live m old fs vm main bp ra g data index bytes pos capacity.toNat (d + 1)
      ordinal count t)
    (ctx : ParseInput p live m old g data capacity bytes)
    (bound : bytes.length ≤ 10000) (more : pos < bytes.length)
    (valid : Spend.Parses (bytes.drop pos)) (depth : d + 1 ≤ 1000) :
    CheckedArrives p t (fun w => w.mem = repeatCall t.mem (child old) vm ordinal ∧
      PushReady live m old fs vm main bp ra g data index bytes pos capacity.toNat (d + 1)
        (ordinal + 1) count w) := by
  have access := env.access ctx
  have space := env.space ctx (d := d) (by omega)
  obtain ⟨pc, top, thread, seg, lo, hi, nil⟩ := at_.entry
  have method := env.images.method.after at_.kept
  have loop := env.images.loop.after at_.kept
  have empty := at_.context.2.2.2.1
  have size : readLE t.mem (vm + 296) 8 = word (d + 1) := by
    simpa [BitVec.add_assoc] using at_.header.2.1
  refine arrives_mono (repeatAfter pc top thread seg lo hi nil at_.input at_.position size access
    space.write at_.saved method.1 loop.1 loop.2.1 empty depth more bound) fun w again => ?_
  exact ⟨again.2.2.2.2.2.2.2.2, (again.restore at_.input at_.header at_.current at_.charged access
    space env.held.engine env.free at_.saved at_.err at_.kept at_.context more valid).2⟩

end BtcLean.Impl.ISA.X86.Execute
