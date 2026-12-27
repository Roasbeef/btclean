import BtcLean.Impl.ISA.X86.EngineCaller
import BtcLean.Impl.ISA.X86.EngineResult

/-!
  # btcd refuses a spend with two empty scripts on x86-64

  If both scripts are empty, then no item can be on the stack at the end. NewEngine finds
  this out before it creates an engine.

  Checked claims: for two empty scripts NewEngine returns no engine and an error, and the full
  Script check refuses the spend as well.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script

/-- NewEngine copies the error for two empty scripts and returns it. It makes no other call
to the runtime. -/
def RejectedEmpty (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (m : Memory) (r : Nat → Word) (f : Flags) (verdict : Bool) : Prop :=
  ∃ s t, CheckedTrace p ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ s ∧ s.pc = btcdAMD64ConvTBase ∧
    Mapped btcdAMD64ConvTBase btcdAMD64ConvT s.mem ∧ respond s = some t ∧
    Returns p t (Rejected live m r sp fs verdict)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {m : Memory} {r : Nat → Word} {f : Flags} {old fs ra : Word} {i room : Nat}
  {flags : Script.Flags} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {sc : Word}

/-- NewEngine refuses a spend with two empty scripts, and so does the Script rule. -/
theorem EngineCaller.refuses_empty
    {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length
      ([] : List UInt8).length}
    (h : EngineCaller p live I respond H a room m r f old fs ra (sig := []) (pk := []) at_ flags
      ⟨coins.map Coin.output, i, tx⟩ sc)
    (box : Loaded live old m btcdAMD64ConvTBase btcdAMD64ConvT
      (UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size))
    (table : Loaded live old m btcdAMD64ErrorITabBase btcdAMD64ErrorITab
      (UserSpan p.readable btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size))
    (runtime : Runtime p respond live ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = []) (right : coin.output.scriptPubKey.code.val = []) :
    RejectedEmpty p live respond old fs m r f (scriptCheck flags coins i tx) := by
  have env := h.setup
  have image := env.engine
  have top := h.top
  have place (off n : Nat) (fits : off + n ≤ 296) :
      UserSpan p.readable (old + BitVec.ofNat 64 off) n := env.read.field off n fits
  have room : (readLE m (r 14 + 16) 8).toNat < (old + 136).toNat := by
    have low := h.unlocking.access.layout.read.1
    have high := env.read.1
    have guard := h.parser.room
    have eq := congrArg BitVec.toNat (child_top old)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child old).toNat + 232) % 2 ^ 64 = old.toNat at eq
    change _ < (old.toNat + 136) % 2 ^ 64
    omega
  have caller : Span live (old + 192) 16 := by
    simpa [BitVec.add_assoc] using env.frame.field 120 16 (by decide)
  exact returns_empty ordered selected spent left right image.1 image.2.1 image.2.2.2 env.write
    at_ h.size top h.unlocking.access.guard room box.1 box.2.2.2 table.1 table.2.2.2
    (place 128 24 (by decide)) (by rw [← top]; exact h.link.1) h.zero.1 h.zero.2
    (by simpa using place 0 8 (by decide)) (place 192 8 (by decide)) (place 200 8 (by decide))
    image.2.2.1 table.2.2.1 caller runtime

end BtcLean.Impl.ISA.X86.NewEngine
