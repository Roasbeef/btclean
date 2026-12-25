import BtcLean.Impl.ISA.RV64.EngineFetched
import BtcLean.Impl.ISA.RV64.EngineRefusal

/-!
  # The premises for the end of NewEngine on RV64

  Both ways through the end of the constructor need these facts: the way with a source of
  spent outputs, and the way without one.

  Checked claims:
  * None. This file has a definition.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.FetchPrevOut (GivesTable GivesOutput ViaTable ViaFetch)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What the end of the constructor needs. -/
structure Ending (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (old : Word) (m : Memory) (r : Nat → Word) : Prop where
  /-- The code of the constructor, and the frame. -/
  setup : Setup p live old m
  /-- The live bytes lie outside all frames. -/
  free : StackClear live old
  /-- So do the engine and the pair. -/
  apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
    Clear old vm 440 ∧ Clear old pair 48
  /-- The function that looks for the spent output. -/
  fetch : Loaded live old m btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut
    (TextAccess p btcdRV64FetchInputPrevOutBase btcdRV64FetchInputPrevOut.size)
  /-- The tokenizer. -/
  parser : ParserImage p live m old (r 27)
  /-- The locking script. -/
  locking : ∃ pk, ParseInput p live m old (r 27) (r 10) (r 12) pk
  /-- The stack pointer. -/
  top : r 2 = old + 200
  /-- The return address. -/
  link : r 1 &&& ~~~1 = r 1
  /-- The cached hashes. -/
  cache : r 17 ≠ 0
  /-- The header of the transaction. -/
  source : Transaction p live old (r 13)
  /-- The type of the stack slots. -/
  stack : StackSetup p live old m

end BtcLean.Impl.ISA.RV64.NewEngine
