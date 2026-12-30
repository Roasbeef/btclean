module shrincsdiff

go 1.26.10

require github.com/btcsuite/btcd/shrincs v0.0.0

// The shrincs package is not yet in a tagged btcd release, so the generator
// builds against a local checkout. Point this at the shrincs directory of a
// btcd checkout at commit d6721aa (see README.md).
replace github.com/btcsuite/btcd/shrincs => ../../../../btcd/shrincs
