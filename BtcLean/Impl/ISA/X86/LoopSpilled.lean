import BtcLean.Impl.ISA.X86.LoopDispatch
import BtcLean.Impl.ISA.X86.LoopOpcode

/-!
  # The arguments that btcd's x86-64 dispatcher keeps on the stack

  Checked claims:
  * After the stores of the dispatcher its argument slots contain the engine and
    the pushed bytes.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The arguments of the dispatcher in its argument slots. The frame of the
dispatcher starts at `sp`. -/
structure Spilled (vm : Word) (data : Item) (sp : Word) (m : Memory) : Prop where
  /-- The engine. -/
  vm : readLE m (sp + word 112) 8 = vm
  /-- The address of the pushed bytes. -/
  ptr : readLE m (sp + word 128) 8 = data.ptr
  /-- The number of the pushed bytes. -/
  len : readLE m (sp + word 136) 8 = word data.bytes.length
  /-- The capacity of the pushed bytes. -/
  cap : readLE m (sp + word 144) 8 = word data.cap

/-- The dispatcher stores its arguments. -/
theorem saved_spilled {vm op sp : Word} {data : Item} {r : Nat → Word} {m : Memory}
    (args : dispatchArgs vm op data r) : Spilled vm data sp (saved m sp r) :=
  ⟨(Segwit.puts_new rfl).trans args.1, (Segwit.puts_new rfl).trans args.2.2.1,
    (Segwit.puts_new rfl).trans args.2.2.2.1, (Segwit.puts_new rfl).trans args.2.2.2.2⟩

end BtcLean.Impl.ISA.X86.Loop
