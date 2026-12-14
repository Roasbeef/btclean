import BtcLean.Impl.ISA.X86.EngineWitnessHashItems

/-!
  # The x86-64 Step after HASH160

  Checked claims:
  * The checked depth test accepts three entries and the main
    loop enters Step again on byte two of the locking script.
  * The second operation charge and all three items survive.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

variable {post t : State}

/-- The tokenizer's next step processes the immediate 20-byte push,
including any bytes that would denote opcodes outside a push. -/
theorem readHash (size : h.length = 20) :
    Script.Token.read 20 (h ++ [136, 172]) = some (⟨20, h⟩, [136, 172]) := by
  have read := Script.Token.read_pushEncoding (data := h) (by omega) [136, 172]
  rw [size] at read
  exact read

/-- The locking suffix at byte two still parses in full. -/
theorem afterHashParses (size : h.length = 20) :
    Parses ((Script.payToPubKeyHashScript h).drop 2) := by
  rw [keyHashEncoding size]
  exact (parses_cons _ _).mpr ⟨_, _, readHash size, (parses_cons _ _).mpr
    ⟨⟨136, []⟩, [172], rfl, (parses_cons _ _).mpr ⟨⟨172, []⟩, [], rfl, parses_nil⟩⟩⟩

/-- The Step reentry has consumed two opcodes and retains the two
charged operations and all three stack items at the locking push. -/
theorem HashBack.againFramed (back : HashBack post t)
    (stack : PublishedStack m t.mem sig signature key)
    (fields : NextLock t.mem (Script.payToPubKeyHashScript h))
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (images : Images permissions live old m) (size : h.length = 20) :
    ∃ v, CheckedTrace permissions t v ∧
      PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000 0x9000 1
        (Script.payToPubKeyHashScript h) 2 25 3 2 2 v ∧
      HashItems v.mem sig signature key ∧
      PushFrame (child old) (window 0) (window 2) t.mem v.mem := by
  have more : 2 < (Script.payToPubKeyHashScript h).length := by rw [keyHashLength size]; decide
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have engine : Allocated permissions live old (window 0) 440 :=
    allocate initial (by decide) (by decide)
  have total : readLE t.mem (window 0 + 296) 8 = word 3 := stack.head.2.1
  obtain ⟨_, v, trace, entry⟩ := repeatAfter (d := 3) back.pc back.top back.thread.1
    back.thread.2 back.zero.1 back.zero.2 back.nil.1 fields.input stack.index total
    fields.access fields.space.write stack.links.saved (images.method.after stack.kept).1
    (images.loop.after stack.kept).1 images.loop.2.1 fields.context.2.2.2.1
    (by decide) more bound
  obtain ⟨_, ready⟩ := entry.restore (d := 2) fields.input stack.head fields.current stack.charge
    fields.access {fields.space with room := by decide} engine stackClear stack.links.saved
    fields.err stack.kept fields.context more (afterHashParses size)
  obtain ⟨_, _, _, _, _, _, _, _, mem⟩ := entry
  refine ⟨v, trace, ready, stack.items.keep src stack.kept ready.kept ?_ ?_, ?_⟩
  · intro off k fits
    rw [mem, repeatCall]
    have link := fields.space.frame.flip.field off k (by omega)
    have pos := fields.space.away.flip.field off k (by omega)
    exact ((link.storeField 376 8 (by decide)).read_store _ _).trans
      ((pos.storeField 160 8 (by decide)).read_store _ _)
  all_goals rw [mem]; exact PushFrame.again _ _ _ _ _

/-- The original caller obtains the same Step and stack after advancing. -/
theorem HashBack.again (back : HashBack post t)
    (stack : PublishedStack m t.mem sig signature key)
    (fields : NextLock t.mem (Script.payToPubKeyHashScript h))
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (images : Images permissions live old m) (size : h.length = 20) :
    ∃ v, CheckedTrace permissions t v ∧
      PushReady live m old 0 (window 0) (window 2) 0x7318 0x5000 0x6000 0x9000 1
        (Script.payToPubKeyHashScript h) 2 25 3 2 2 v ∧
      HashItems v.mem sig signature key := by
  obtain ⟨v, trace, ready, items, _⟩ := back.againFramed stack fields src images size
  exact ⟨v, trace, ready, items⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
