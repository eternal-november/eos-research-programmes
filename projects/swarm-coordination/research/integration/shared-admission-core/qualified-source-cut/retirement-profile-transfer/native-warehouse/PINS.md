# Reconstruct selected sources

- parent.py is profile.py from PR #950, merge 5c8d4f0fcbcc61fdf20da9ebcc6baa87de9332f5, under retirement-profile-transfer. The run checks its Git blob. Only its frozen consumer, data definition and comparison predicates are loaded, without its top-level tests.
- isolated.py, native_source.py and RWARE-LICENSE are listed with exact Git blob pins in the vintage SOURCE file of PR #628 (replay directory, merge 777a28abb23ba9ccf9a98d0d14e0fb845907c5a8). native_source.py is RWARE warehouse.py from 96fbc64e3eae5fee915e0d390f864fa06ddccd47; the selector checks this native blob before interpreting its chosen functions. The headless adapter uses NumPy and the existing pinned dependency shims.
- charge.cpp is unchanged from PR #950. The upstream replay shim and six radio blobs use the same pins as #950 inputs; use the identical extractor from archive transfer #719. All are present in the Space bundle. Run sh replay.sh with Python/NumPy and a C++17 compiler.
