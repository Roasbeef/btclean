import BtcLean.Impl.ISA.RV64.EngineProgramCaller
import BtcLean.Impl.ISA.RV64.LoopLongCall

/-!
  # The call of Execute with a long witness on RV64

  NewEngine returned an engine for a spend whose witness has more items than the table of the
  main stack can take. Neither the inputs of the caller nor the witness contain the header of the
  main stack in the engine, so Execute can move the table.

  Checked claims:
  * `EngineCaller.long_call`: the premises of Execute about a long witness hold for the new
    engine.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

variable {p : Permissions} {live I K : Word → Prop} {respond : State → Option State}
  {rest : State → State → Prop} {S V E : Service} {H : GoHeap} {a : StackArea}
  {room space i count need fee spare e sum inner deep big d rate : Nat} {m : Memory}
  {r : Nat → Word} {old vm pair main alt wit : Word} {sig pk : List UInt8} {lib : Library}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {items : List Item} {hash : Bool}
  {g : Fin 4 → Word}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count sig.length}

/-- The premises of Execute about a long witness hold for the new engine. -/
theorem EngineCaller.long_call
    (h : EngineCaller p live I respond rest S V E H a room m r old (pk := pk) at_ flags ctx)
    (A : ProgramCaller p lib H V E I m r ctx i wit items space e sum inner need deep big)
    (L : LongSupplies p lib H need d rate items.length)
    (ret : Built hash g rest p live respond old vm pair main alt r m at_.script (word sig.length)
      at_.cap s) (arrival : Arrival p H a (r 27) K vm pair main alt s.mem)
    (wide : ∀ x, I x → K x := by exact fun _ mem => mem) :
    LongCall (startJob p H flags ctx (spot vm pair main alt at_.script at_.cap)
      (given sig pk at_.script at_.cap r) (headless vm (taken vm pair K)) s.mem fee need) lib
        (opening a (r 27) vm pair K spare) wit items d rate s.mem where
  three := rfl
  supplies := L
  witness :=
    have apart (x : Word) (mem : I x) : ¬Hits (vm + 288, 24) x := fun hit => by
      have := arrival.engine.apart x (wide x mem)
      dsimp only [Hits] at hit
      bv_omega
    A.witness.kept fun x mem => ⟨⟨.inl (wide x mem), apart x mem⟩, h.same ret x mem⟩
  freed := ⟨fun J heap extra x mem => ⟨⟨(extra x mem).1, mem.2⟩, (extra x mem).2⟩,
    guard_headless arrival⟩

end BtcLean.Impl.ISA.RV64.NewEngine
