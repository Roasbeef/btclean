import BtcLean.Impl.ISA.RV64.Chain.CountState
import BtcLean.Impl.ISA.RV64.Chain.Go.TextByte
import BtcLean.Impl.ISA.RV64.Chain.NextOut

/-!
  # Loops over the opcodes of a script

  A function of btcd that walks over a script has its tokenizer in its frame.

  Checked claims:
  * `PushSlice.text`: the data of a push are bytes of the script.
  * `PushSlice.nil`: a slice without data.
  * `PushSlice.short`: the data are not longer than the script.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- A function with a frame of `size` bytes at `sp` runs for a caller with the registers `u` and
the memory `start`. It may write to `w` bytes for its arguments. The tokenizer at `t` has a script
of `n` bytes at `d` and stands at `off`. -/
structure TokenLoop (G : Program) (S : Given) (u : Nat → Word) (start : Memory) (sp t : Word)
    (size w depth : Nat) (d : Word) (cap n off : Nat) (m : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G S ⟨u 2, [(u 2 + 8#64, w)], 2 * G.fee, start⟩ sp depth
    [(sp, size), (u 2 + 8#64, w)] [(sp, size), (u 2 + 8#64, w)] [] (2 * G.fee) m
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (sp, size)
  /-- The return address. -/
  back : readLE m sp 8 = u 1
  /-- It is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The register of the goroutine. -/
  thread : u 27 = G.thread
  /-- The tokenizer. -/
  at_ : TokenizerAt m t d cap n off

/-- An empty slice. -/
theorem PushSlice.nil {d p : Word} {script : List UInt8} : PushSlice d script [] p 0#64 0#64 :=
  ⟨rfl, ⟨0, rfl, Nat.le_refl 0, by omega⟩, fun any => absurd rfl any⟩

/-- The data of a push lie in the script. -/
theorem PushSlice.text {G : Program} {S : Given} {d p len cap : Word} {script data : List UInt8}
    (slice : PushSlice d script data p len cap) (text : Text G S d script) (any : data ≠ []) :
    Text G S p data := by
  obtain ⟨k, rest, le, eq, rfl⟩ := slice.place any
  have := text.drop le
  rw [eq] at this
  exact this.left

/-- They are not longer than the script. -/
theorem PushSlice.short {d p len cap : Word} {script data : List UInt8}
    (slice : PushSlice d script data p len cap) : data.length ≤ script.length := by
  by_cases any : data = []
  · subst any
    exact Nat.zero_le _
  obtain ⟨k, rest, le, eq, -⟩ := slice.place any
  have := congrArg List.length eq
  rw [List.length_drop, List.length_append] at this
  omega

end BtcLean.Impl.ISA.RV64.Chain
