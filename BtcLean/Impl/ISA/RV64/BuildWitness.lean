import BtcLean.Impl.ISA.RV64.BuildWitnessReturn

/-!
  # The RV64 btcd helper returns ErrWitnessUnexpected

  The constructor has already parsed the represented locking
  script. It passes the original slice and a witness-presence
  byte to buildWitnessProgram. The engine's script-hash marker
  is clear. No witness element is accessed on this path.

  Checked claims:
  * The original parser and constructor supply the helper permissions.
  * On every locking script outside the witness template, the
    linked helper checks that script and boxes error number 63.
  * The helper returns the boxed error through a checked return
    and preserves the constructor's link and live caller memory.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp vm data ra : Word}
  {bytes : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old g cap : Word} {respond : State → Option State}
  {s t : State}

/-- The constructor and parser layout gives both linked functions
their stack slots, guard check and represented locking script bytes. -/
theorem testResources (env : Setup p live old m) (parser : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data cap bytes) (free : StackClear live old)
    (kept : Preserved live old 296 m heap) (stack : r 2 = old) (thread : r 27 = g) :
    Span p.readable (frame old) 153 ∧ Span p.writable (frame old) 153 ∧
    (frame old).toNat % 8 = 0 ∧ DataAccess p.readable (r 27 + 16) 8 ∧
    (readLE heap (r 27 + 16) 8).toNat < (r 2).toNat ∧ bytes.length < 2 ^ 64 ∧
    Span p.readable data bytes.length ∧ DisjointRead (frame old) 153 data bytes.length ∧
    ∀ i (hi : i < bytes.length), heap (data + word i) = bytes[i].toBitVec := by
  have layout := ctx.access.layout
  have read := region layout.read env.read
  have write := region layout.write env.write
  have aligned : (frame old).toNat % 8 = 0 :=
    (Spend.rvSlot (off := 8) (n := 8) (Execute.region layout.write env.write)
      (Execute.aligned layout.write layout.aligned) (by decide) (by decide) (by decide)).1
  have guard : DataAccess p.readable (r 27 + 16) 8 := by rw [thread]; exact ctx.access.guard
  have room : (readLE heap (r 27 + 16) 8).toNat < (r 2).toNat := by
    rw [thread, kept _ _ parser.guard parser.apart, stack]
    have bound := Execute.base_nat layout.write
    have enough := (Execute.enough layout.write env.write parser.room).2.2
    omega
  have bound : bytes.length < 2 ^ 64 := by have := ctx.fits; omega
  have readable : Span p.readable data bytes.length := by
    by_cases h : 0 < bytes.length
    · exact (ctx.access.lookup 0 h).2.2.1
    have size : bytes.length = 0 := by omega
    rw [size]
    exact ⟨by omega, fun i hi => by omega⟩
  have apart := separate (free _ _ ctx.backing ctx.outside.1)
  have contents (i : Nat) (hi : i < bytes.length) : heap (data + word i) = bytes[i].toBitVec :=
    (kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi)
  exact ⟨read, write, aligned, guard, room, bound, readable, apart, contents⟩

/-- With a clear script-hash marker, a set witness-presence byte
and a locking slice rejected by the independent witness parser, the
linked helper returns ErrWitnessUnexpected. The only runtime response
copies the local error and preserves both active return links. -/
theorem run (env : Setup p live old m) (parser : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data cap bytes) (image : Image p live m old)
    (free : StackClear live old) (kept : Preserved live old 296 m s.mem)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (plain : readLE s.mem (vm + 82) 1 = 0)
    (entry : s.pc = btcdRV64BuildWitnessProgramBase) (stack : s.regs 2 = old)
    (thread : s.regs 27 = g) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (dst : s.regs 10 = vm) (ptr : s.regs 14 = data) (len : s.regs 15 = word bytes.length)
    (witness : s.regs 17 = 1) (absent : Script.witnessProgram? bytes = none)
    (runtime : Runtime p respond (protect live old) s) :
    ∃ u, ViaBox p respond old s u ∧ Returns p u (Rejected live m old s) := by
  obtain ⟨pc, rs, out⟩ := s
  dsimp only at entry stack thread even dst ptr len witness kept plain
  subst pc vm
  obtain ⟨read, write, aligned, guard, room, bound, readable, apart, contents⟩ :=
    testResources env parser ctx free kept stack thread
  have current := image.after kept
  have safe := separate (free _ _ current.build.2.2.1 current.build.2.2.2)
  have gap := separate (free _ _ current.test.2.2.1 current.test.2.2.2)
  obtain ⟨cut, via⟩ :=
    test_none current.build.1 current.build.2.1 safe current.test.1 current.test.2.1 gap
      write aligned (stack.trans (caller old).symm) guard room witness ptr len bound
      readable apart contents absent
  have marker : DataAccess p.readable (rs 10 + 82) 1 :=
    ⟨Nat.mod_one _, engine.1.2.1.field 82 1 (by decide)⟩
  exact reject env image free kept read write aligned marker ((separate clear).field 82 1
    (by decide)) plain even via runtime

end BtcLean.Impl.ISA.RV64.BuildWitness
