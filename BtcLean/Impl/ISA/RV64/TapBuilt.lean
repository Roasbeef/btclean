import BtcLean.Impl.ISA.RV64.TapBase

/-!
  # The engine for a Taproot spend on btcd for RV64

  NewEngine returned an engine with some table of spent outputs.

  Checked claims:
  * The engine fits the premises that Execute has for each Taproot spend.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV hiding entry
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Execute (base)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (pushCode)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (BuiltWith)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {m : Memory} {r : Nat → Word} {depth i n c : Nat} {old ra wit vm pair main alt q len cap : Word}
  {key : List UInt8} {flags : Script.Flags} {s : State}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i c 0}

/-- NewEngine leaves the inputs of Execute alone. -/
theorem TapBase.frame
    (h : TapBase p live I respond H depth n m r old ra wit at_ flags key)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 1 (r 10 + 2) (word 32)
      (r 12 + -2) q len cap s)
    (w : Execute.World p H J s.mem old (r 27) vm pair main depth) (wide : ∀ x, I x → J x) :
    GoFrame p H ⟨base old, depth, 392⟩ (r 27) I m s.mem := by
  obtain ⟨-, -, -, -, -, -, -, -, -, data⟩ := ok
  have same (x : Word) (input : I x) : s.mem x = m x := by
    obtain ⟨alive, away⟩ := h.inputs x input
    refine ScriptHash.byte_of_read (data.kept x 1 ⟨by have := x.isLt; omega, fun j hj => ?_⟩
      (ScriptHash.at_byte away))
    obtain rfl : j = 0 := by omega
    simpa using alive
  exact
    { w.frame with
      guard := ⟨w.frame.guard.1, w.frame.guard.2.1, h.bound⟩
      bound := by
        rw [← Taproot.read_kept (P := I) same h.bound]
        exact w.frame.bound
      mark := by
        rw [← Taproot.read_kept (P := I) same h.bound]
        exact w.frame.mark
      off := fun x input => w.frame.off x (wide x input)
      same := same
      safe := fun x input => w.frame.safe x (wide x input) }

/-- The engine of the constructor fits the premises of Execute. -/
theorem TapBase.opened
    (h : TapBase p live I respond H depth n m r old ra wit at_ flags key)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 1 (r 10 + 2) (word 32)
      (r 12 + -2) q len cap s)
    (w : Execute.World p H J s.mem old (r 27) vm pair main depth) (wide : ∀ x, I x → J x)
    (cached : writerAssert.Cached p H s.mem) (present : r 10 + 2 ≠ 0) :
    TapOpened p (Responds respond) H J s.mem old (r 27) vm pair main (r 10) (r 12) wit depth n
      key := by
  have frame := h.frame ok w wide
  have same := frame.same
  have args := ok.arguments
  have zeros := ok.zeros
  have headers := ok.headers
  have found := ok.found
  have fresh := ok.fresh
  have push := ok.pushFields
  obtain ⟨-, -, -, -, -, -, -, items, -, data⟩ := ok
  have cells : Span (roots live vm pair) vm 440 := data.engine.protectedSpan.mono fun _ => .inl
  have link {t : Word × Array (BitVec 8)} (l : Linked p I m t) :
      Linked p J s.mem t :=
    ⟨l.1, l.2.1.mono wide, l.now frame⟩
  have word_ : readLE s.mem (vm + word 0) 4 = Spend.flagWord flags :=
    args.1.trans (by rw [h.mask]; rfl)
  exact {
    world := w
    room := h.room
    aligned := ⟨data.engine.2.2.1, items.2.2.1⟩
    apart := items.apart cells
    tools := h.tools.after frame wide
    push := pushCode (vm := vm) (main := main) ⟨h.push.text, h.push.jump, h.push.make, h.push.type,
      h.push.barrier, h.push.alloc⟩ wide same
    program := link h.program
    locking :=
      { h.lockAt with
        backing := h.script.mono wide
        contents := fun j hj => (same _ (h.script.2 j hj)).trans (h.lockAt.contents j hj) }
    size := h.size
    yes := h.yes
    fields := push
    header := headers.2.2.1
    plain := zeros.1
    callback := zeros.2.1
    unmarked := zeros.2.2.2.2.1
    fresh := by
      rw [← h.length.2]
      exact fresh
    counters := ⟨zeros.2.2.1, zeros.2.2.2.1⟩
    found := ⟨by
      rw [show readLE s.mem (vm + word 392) 8 = r 10 + 2 from found.2.1]
      exact present, found.2.2.1⟩
    version := found.1
    active := by
      rw [word_]
      have on := h.rules.2.2
      generalize flags = f at on
      cases f
      decide +revert +kernel
    rows := ⟨h.rows.1, fun j hj => ⟨(h.rows.2 j hj).1, wide _ (h.rows.2 j hj).2⟩⟩
    rowsAligned := h.rowsAligned
    cached := cached
    steady := h.steady
    boxes := h.boxes }


end BtcLean.Impl.ISA.RV64.WitnessKeyPath
